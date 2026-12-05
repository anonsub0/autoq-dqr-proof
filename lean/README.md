# AutoQ DQR safety proof in Lean

[`AutoQ.World.dqr_linearizable`](AutoQ/Linearization.lean#L220) mechanizes the paper’s *DQR read safety* theorem in the *Correctness* subsection. For a finite state-machine replication (SMR) history whose completed reads satisfy the DQR conditions, it derives freshness for both return paths and constructs a legal order of reads and writes that respects real-time precedence.

The proof takes Paxos recovery, same-ballot ownership transfer, and execution on a committed log prefix as inputs. See [Proof assumptions](#proof-assumptions) and the companion [TLA+ model and TLC results](../tla/README.md).

## Check the proof

Run these commands from the directory containing this README with the pinned [Lean 4.19.0 toolchain](lean-toolchain). The project uses only Lean’s standard library.

```sh
lake build
lake env lean Audit.lean
```

The build treats warnings as errors. [`Audit.lean`](Audit.lean) prints the main theorem types and their logical axioms. The reported dependencies are drawn from `propext`, `Classical.choice`, and `Quot.sound`. The theorem types show the hypotheses that callers must supply.

## Follow the paper’s proof

Here, the *invocation frontier* is the greatest log index already committed when the read starts.

1. **Configuration discovery.** [`terminal_not_old`](AutoQ/Safety.lean#L8) shows that the final matched configuration is at least as new as the configuration at invocation.
2. **Entry selected for the rinse.** [`rinse_confirms_config`](AutoQ/Safety.lean#L41) derives the configuration match from the target match and the target's original prefix. [`query_bound`](AutoQ/Safety.lean#L51) then shows that the matched target reaches the invocation frontier. Targets are ranked by original proposal ballot, then by log index.
3. **Leader fast path.** [`leader_fast_path`](AutoQ/Safety.lean#L81) uses a direct configuration match and derives the same bound from the qualifying leader’s committed prefix. An ordinary uncommitted tail can remain pending while the read returns.
4. **DQR read safety.** [`completed_read_safety`](AutoQ/Safety.lean#L146) derives freshness for either return path and carries through the supplied committed-prefix guarantee. [`World.dqr_linearizable`](AutoQ/Linearization.lean#L220) places each read after exactly the writes in its applied prefix and proves that the resulting order respects real time and gives the recorded read answers.

## Proof assumptions

- **Paxos backend.** [`PaxosRecovery`](AutoQ/Model.lean#L242) supplies preservation of earlier commitments in the recovered prefix and current-round commitment based on prefix acknowledgments. [`Paxos.same_round_knowledge`](AutoQ/Model.lean#L254) supplies the current owner’s knowledge of earlier commitments in its own ballot, including after handoff. [`history_preserves_prefix`](AutoQ/History.lean#L28) composes the assumed per-step prefix guarantee over a finite history.
- **Configurations and replies.** [`ConfigHistory`](AutoQ/Model.lean#L101) describes the chosen configuration chain and requires a matched proposal to preserve the configurations in its original prefix. [`RinseEvidence`](AutoQ/Model.lean#L194) supplies the configuration payload from the reader's and eligible responders' accepted prefixes. [`ReadEvidence`](AutoQ/Model.lean#L258) supplies the vote sets and the information preserved in fresh replies. The proof derives quorum intersection from the steady-state and transition widths in [`Quorums.lean`](AutoQ/Quorums.lean#L37).
- **Read completion and execution.** [`CompletedRead`](AutoQ/Safety.lean#L128) supplies a terminal query, evidence for the rinse or leader return, and application through a committed cut. [`World`](AutoQ/Linearization.lean#L32) supplies a coherent committed-log timeline and correct execution of read queries on those prefixes. Correct write return values belong to the underlying SMR implementation.

The scope is a fixed replica set with serialized configuration transitions and retained logs. Message handlers, compaction, liveness, and a refinement proof connecting the Rust implementation or arbitrary TLA+ traces to these assumptions are outside the mechanization.

## Inspect the assumptions

- **Could the history assumptions already imply freshness?** The checked stale-read example returns a correct answer from an old committed prefix and has no linearization. [`world_does_not_assume_linearizability`](AutoQ/AssumptionChecks.lean#L41)
- **Does recovery imply same-ballot ownership knowledge?** The second countermodel satisfies the recovery contract and the current-round leader check but lacks knowledge of an earlier commitment in the same ballot. [`ownership_contract_is_essential`](AutoQ/AssumptionChecks.lean#L96)
- **Can metadata from replicas that never responded affect the target?** The target is invariant under changes to their placeholder metadata. [`target_ignores_unobserved`](AutoQ/Observation.lean#L16)

[`Examples.lean`](AutoQ/Examples.lean) includes a rinse of a committed entry after its configuration, a leader fast read with a pending write, rejection of a different-ballot replacement, and an SMR history with overlapping operations.
