----------------------------- MODULE AutoQ -----------------------------
\* Modular model of the paper's DQR/DQI rules, not the Rust implementation.
\* Recovery abstracts inherited prefix-based Paxos safety; it does not prove
\* prepare-quorum correctness. No read freshness bound is a transition guard.
\* Entry tags use the proposal ballot and survive recovery. Acceptance and
\* commitment frontiers track the ballots in which they were established.
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Nodes, Reads, InitialRead, MaxSlots, MaxRounds, MaxReads,
          CheckCommitRound, CheckEntryBallot
ASSUME /\ Nodes # {} /\ Reads \subseteq 1..Cardinality(Nodes)
       /\ InitialRead \in Reads /\ MaxSlots > 0 /\ MaxRounds > 0
       /\ MaxReads > 0
VARIABLE s
vars == <<s>>
N == Cardinality(Nodes)
W(r) == N-r+1
Min(a,b) == IF a < b THEN a ELSE b
Max(S) == CHOOSE x \in S : \A y \in S : y <= x
Prefix(a,b) == /\ Len(a) <= Len(b) /\ a = SubSeq(b,1,Len(a))
Tag(l,i) == IF i=0 THEN [pos |-> 0, bal |-> 0]
           ELSE [pos |-> i, bal |-> l[i].bal]
ConfigTag(c) == [pos |-> c.pos, bal |-> c.bal]
LaterEntry(a,b) == IF a.bal > b.bal \/ (a.bal=b.bal /\ a.pos >= b.pos)
                  THEN a ELSE b
Cfg(l) == LET i == Max({0} \cup {j \in 1..Len(l) : l[j].kind="config"})
          IN IF i=0 THEN [pos |-> 0, bal |-> 0, r |-> InitialRead]
             ELSE [pos |-> i, bal |-> l[i].bal, r |-> l[i].r]
\* Global specification state selects valid write widths. This abstracts,
\* rather than verifies, each owner's local configuration reconstruction.
Active == Cfg(SubSeq(s.chosen,1,s.commit)).r
Pending == Cfg(s.log).pos > s.commit
WriteWidth == IF Pending THEN N-Min(Active,Cfg(s.log).r)+1 ELSE W(Active)
Ack(logs,rounds,i) == {n \in Nodes : rounds[n]=s.round
                     /\ Len(logs[n]) >= i
                     /\ SubSeq(logs[n],1,i)=SubSeq(s.log,1,i)}
Eligible(logs,rounds,i) ==
  \A j \in (Len(s.chosen)+1)..i :
    Cardinality(Ack(logs,rounds,j)) >= s.log[j].width
NewChosen(logs,rounds) ==
  LET i == Max({Len(s.chosen)} \cup
               {j \in (Len(s.chosen)+1)..Len(s.log) : Eligible(logs,rounds,j)})
  IN s.chosen \o SubSeq(s.log,Len(s.chosen)+1,i)
\* Only Learn creates evidence that a particular tagged entry committed.
\* An acceptance, promise, or numeric frontier alone cannot create it.
Evidence(l,i) == {Tag(l,j) : j \in 1..i}
Matches(t) == IF t.pos=0 THEN TRUE ELSE
  /\ t.pos <= s.commit
  /\ IF CheckEntryBallot THEN
       [pos |-> t.pos, bal |-> t.bal] \in s.certificates
     ELSE TRUE
EmptyReply == [idx |-> 0, tag |-> [pos |-> 0,bal |-> 0],
               cfg |-> [pos |-> 0,bal |-> 0,r |-> InitialRead],
               round |-> 0, isLeader |-> FALSE, ci |-> 0, cb |-> 0]
Init == s = [round |-> 1, leader |-> CHOOSE n \in Nodes : TRUE,
             live |-> Nodes, log |-> <<>>, chosen |-> <<>>, commit |-> 0,
             certificates |-> {},
             logs |-> [n \in Nodes |-> <<>>],
             promise |-> [n \in Nodes |->
                 IF n=(CHOOSE p \in Nodes : TRUE) THEN 1 ELSE 0],
             accRound |-> [n \in Nodes |-> 0],
             known |-> 0, commitRound |-> 0,
             ownerRound |-> [n \in Nodes |->
                 IF n=(CHOOSE p \in Nodes : TRUE) THEN 1 ELSE 0],
             savedKnown |-> [n \in Nodes |-> 0],
             savedCommitRound |-> [n \in Nodes |-> 0],
             phase |-> "idle", reads |-> 0, seen |-> {},
             replies |-> [n \in Nodes |-> EmptyReply],
             cfg |-> [pos |-> 0,bal |-> 0,r |-> InitialRead],
             start |-> 0,
             startPrefix |-> <<>>, returned |-> 0,
             recovered |-> FALSE, abandoned |-> FALSE, handedOff |-> FALSE]
\* Installation uses the predecessor quorum. Writes during installation use
\* the transitional width, and only commitment activates the new write width.
Propose(kind,r) ==
  /\ s.leader \in s.live /\ Len(s.log)<MaxSlots
  /\ kind \in {"write","config"} /\ r \in Reads
  /\ (kind="write" => r=Active)
  /\ (kind="config" => ~Pending /\ r # Active)
  /\ s'=[s EXCEPT !.log=Append(@,[kind |-> kind, bal |-> s.round,
             r |-> r, width |-> IF kind="config" THEN W(Active) ELSE WriteWidth])]
\* Whole-prefix delivery/acceptance. chosen is a ghost history of decisions;
\* commit records established decisions, known the current owner's frontier.
Accept(n) ==
  /\ n \in s.live /\ s.leader \in s.live
  /\ s.promise[n] <= s.round
  /\ (s.logs[n] # s.log \/ s.accRound[n] # s.round)
  /\ LET logs == [s.logs EXCEPT ![n]=s.log]
         rounds == [s.accRound EXCEPT ![n]=s.round]
     IN s'=[s EXCEPT !.logs=logs, !.accRound=rounds,
                    !.promise[n]=s.round, !.chosen=NewChosen(logs,rounds)]
\* Acknowledgment endpoints, not arbitrary older indices, qualify a frontier
\* in the current round. After recovery these endpoints cover its safe prefix.
\* Use this entry's recorded width: an installation commits under its
\* predecessor width, not under the transitional width of later writes.
Learn(i) ==
  /\ s.leader \in s.live /\ i \in 1..Len(s.chosen)
  /\ \E n \in Nodes : s.accRound[n]=s.round /\ Len(s.logs[n])=i
  /\ Cardinality(Ack(s.logs,s.accRound,i)) >= s.log[i].width
  /\ (i>s.known \/ s.commitRound # s.round)
  /\ s'=[s EXCEPT !.known=i, !.commit=Max({s.commit,i}),
             !.commitRound=s.round, !.certificates=@ \cup Evidence(s.log,i)]
\* Recovery copies the selected prefix, including its original proposal tags.
\* Unchosen tails may be retained or discarded.
Recover(n,candidate) ==
  /\ n \in s.live /\ s.round<MaxRounds
  /\ candidate \in {s.chosen} \cup {s.logs[p] : p \in Nodes}
  /\ Prefix(s.chosen,candidate)
  /\ s'=[s EXCEPT !.round=@+1, !.leader=n,
             !.log=candidate,
             !.promise[n]=s.round+1, !.known=0, !.commitRound=0,
             !.ownerRound[n]=s.round+1,
             !.savedKnown[s.leader]=s.known,
             !.savedCommitRound[s.leader]=s.commitRound,
             !.recovered=TRUE,
             !.abandoned=@ \/ Len(candidate)<Len(s.log)]
\* Recovery fences old consensus actions abstractly, but does not tell every
\* old owner about the new ballot. ownerRound and saved frontiers retain its
\* local read metadata until it observes a higher promise. A same-ballot
\* handoff explicitly revokes the former owner, as required by that contract.
\* Abstract inherited exclusive same-ballot transfer, including commit knowledge.
Handoff(n) ==
  /\ s.leader \in s.live /\ n \in s.live \ {s.leader}
  /\ s.logs[n]=s.log /\ s.accRound[n]=s.round
  /\ s'=[s EXCEPT !.leader=n, !.handedOff=TRUE,
             !.ownerRound[s.leader]=0, !.ownerRound[n]=s.round]
Crash(n) == /\ n \in s.live /\ s'=[s EXCEPT !.live=@ \ {n}]
Restart(n) == /\ n \in Nodes \ s.live /\ s'=[s EXCEPT !.live=@ \cup {n}]
\* One read attempt collects immutable, invocation-fresh response snapshots.
\* A subsequent Begin is a fresh invocation; Abort does not reuse evidence.
Begin(n) ==
  /\ s.phase \in {"idle","done"} /\ s.reads<MaxReads /\ n \in s.live
  /\ s'=[s EXCEPT !.phase="query", !.reads=@+1, !.seen={},
             !.replies=[p \in Nodes |-> EmptyReply], !.cfg=Cfg(s.logs[n]),
             !.start=s.commit, !.startPrefix=SubSeq(s.chosen,1,s.commit)]
Reply(n) ==
  /\ s.phase="query" /\ n \in s.live \ s.seen
  /\ LET c == Cfg(s.logs[n])
         d == LaterEntry(s.cfg,c)
         tag == Tag(s.logs[n],Len(s.logs[n]))
         snap == [idx |-> Len(s.logs[n]), tag |-> tag, cfg |-> c,
                  round |-> s.promise[n],
                  isLeader |-> s.ownerRound[n]>0 /\ s.ownerRound[n]=s.promise[n],
                  ci |-> IF n=s.leader THEN s.known ELSE s.savedKnown[n],
                  cb |-> IF n=s.leader THEN s.commitRound ELSE s.savedCommitRound[n]]
     IN s'=[s EXCEPT !.seen=@ \cup {n}, !.replies[n]=snap, !.cfg=d]
Freeze == /\ s.phase="query" /\ Cardinality(s.seen)>=s.cfg.r
          /\ s'=[s EXCEPT !.phase="wait"]
RinseCandidates ==
  LET g == ConfigTag(s.cfg)
      same == {n \in s.seen : ConfigTag(s.replies[n].cfg)=g}
  IN {g} \cup {s.replies[n].tag : n \in same}
RinseTarget == LET tags == RinseCandidates
               IN CHOOSE t \in tags : \A u \in tags : LaterEntry(t,u)=t
\* The matching target commits its original prefix, including the configuration.
Rinse == /\ s.phase="wait" /\ Matches(RinseTarget)
         /\ s'=[s EXCEPT !.phase="done", !.returned=RinseTarget.pos]
LeaderRead(n) ==
  /\ s.phase="wait" /\ n \in s.seen /\ Matches(s.cfg)
  /\ LET b == Max({s.replies[p].round : p \in s.seen})
         snap == s.replies[n]
     IN /\ snap.isLeader /\ snap.round=b
        /\ (~CheckCommitRound \/ snap.cb=b)
        /\ snap.ci>=s.cfg.pos
        /\ s'=[s EXCEPT !.phase="done", !.returned=snap.ci]
Abort == /\ s.phase \in {"query","wait"}
         /\ s'=[s EXCEPT !.phase="idle"]
Next == \/ \E k \in {"write","config"}, r \in Reads : Propose(k,r)
        \/ \E n \in Nodes : Accept(n) \/ Handoff(n) \/ Crash(n) \/ Restart(n)
                           \/ Begin(n) \/ Reply(n) \/ LeaderRead(n)
        \/ \E i \in 1..MaxSlots : Learn(i)
        \/ \E n \in Nodes, c \in {s.chosen} \cup {s.logs[p] : p \in Nodes} : Recover(n,c)
        \/ Freeze \/ Rinse \/ Abort
Spec == Init /\ [][Next]_vars
\* These are checked conclusions. In particular start <= returned is never
\* required by Rinse or LeaderRead. The model returns the minimum allowed cut.
TypeOK == /\ s.round \in 1..MaxRounds /\ s.leader \in Nodes
          /\ s.live \subseteq Nodes /\ s.seen \subseteq Nodes
          /\ s.phase \in {"idle","query","wait","done"}
          /\ s.commit \in 0..Len(s.chosen) /\ Len(s.chosen)<=MaxSlots
          /\ Len(s.log)<=MaxSlots /\ s.known \in 0..s.commit
          /\ s.commitRound \in 0..s.round /\ s.reads \in 0..MaxReads
          /\ s.returned \in 0..MaxSlots /\ Active \in Reads
          /\ \A n \in Nodes :
                /\ Len(s.logs[n])<=MaxSlots
                /\ s.promise[n] \in 0..s.round
                /\ s.accRound[n] \in 0..s.promise[n]
                /\ s.ownerRound[n] \in 0..s.round
                /\ s.savedKnown[n] \in 0..s.commit
                /\ s.savedCommitRound[n] \in 0..s.round
\* Certificates name the original proposal tag of the chosen entry.
CertificateSoundness == \A e \in s.certificates :
  /\ e.pos \in 1..s.commit /\ e.bal \in 1..s.round
  /\ e=Tag(s.chosen,e.pos)
LeaderPrefix == Prefix(s.chosen,s.log)
ReadSafety == s.phase="done" =>
  /\ s.start <= s.returned /\ s.returned <= s.commit
  /\ s.startPrefix=SubSeq(s.chosen,1,s.start)
PrefixStep == Prefix(s.chosen,s'.chosen)
PrefixPreservation == [][PrefixStep]_vars
=============================================================================
