import AutoQ

-- Reproduce with: lake build && lake env lean Audit.lean
-- Inherited assumptions remain explicit parameters in the theorem types.
-- #print axioms does not validate those parameters; inspect their field types
-- and AssumptionChecks.lean as well as the logical axiom list.
#check AutoQ.Paxos
#check AutoQ.PaxosRecovery
#check AutoQ.Paxos.same_round_knowledge
#check AutoQ.ProposalLog.ordered
#check AutoQ.ReadEvidence.discovery
#check AutoQ.ReadEvidence.start_tag
#check AutoQ.WriteEvidence.represented
#check AutoQ.WriteEvidence.configuration
#check AutoQ.CompletedRead.applied_committed
#check AutoQ.World.applied_answer
#check AutoQ.PaxosRecovery.recovered
#check AutoQ.PaxosRecovery.prefix_ack
#check AutoQ.ReadEvidence.latest_at_start
#check AutoQ.ReadEvidence.write
#check AutoQ.PrefixHistory.step
#check AutoQ.ReadEvidence
#check AutoQ.ConfigHistory.preserves_config_prefix
#check AutoQ.RinseEvidence
#check AutoQ.rinse_confirms_config
#check AutoQ.completed_read_safety
#check AutoQ.World.dqr_linearizable
#print axioms AutoQ.quorum_intersection
#print axioms AutoQ.rinse_confirms_config
#print axioms AutoQ.query_bound
#print axioms AutoQ.leader_fast_path
#print axioms AutoQ.completed_read_safety
#print axioms AutoQ.history_preserves_prefix
#print axioms AutoQ.World.linearizable_of_prefix_reads
#print axioms AutoQ.World.dqr_linearizable
#print axioms AutoQ.Examples.fast_read_with_pending_write
#print axioms AutoQ.Examples.smr_history_linearizable
#print axioms AutoQ.AssumptionChecks.world_does_not_assume_linearizability
#print axioms AutoQ.AssumptionChecks.ownership_contract_is_essential
#print axioms AutoQ.target_ignores_unobserved
