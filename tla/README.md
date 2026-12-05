# AutoQ DQR safety in TLA+

[`AutoQ.tla`](AutoQ.tla) models the protocol described in the paper’s *Dynamic Quorum Reads* subsection. TLC checks that every completed read returns a committed log prefix that includes all entries committed before the read began. The checks explore bounded executions under the inherited Paxos backend guarantees. The companion [Lean proof](../lean/README.md) derives freshness and linearizability for arbitrary finite histories that satisfy its hypotheses.

## Run a quick check

Use Java 17 or newer. From the directory containing this README, download TLA+ tools v1.7.4 (TLC 2.19) and run the same-ballot handoff check.

```sh
curl -fL -o tla2tools.jar \
  https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
shasum tla2tools.jar
./run.sh HandoffChecks.cfg
```

Expected SHA-1 for the jar is `bee4a54f3ee3d4afc347c3240ec2d9e93b075104`. The handoff check should report **22 distinct states, 0 states left on queue**, and `Model checking completed. No error has been found.`

Run [`./check.sh`](check.sh) for nine positive checks and three negative controls. The latter separately remove current-round commitment qualification, exact-ballot matching, or highest-observed-round selection. Each succeeds as a regression test when TLC reports the expected `ReadSafety` violation. The suite writes one local log per configuration. Set `TLA2TOOLS` to an absolute path to use a jar stored elsewhere.

## Results cited in the paper

The [reproduction commands](runs/README.md) use the original scenario modules, configurations, and TLC settings. The logs linked below record the December 3–4, 2026 runs.

After moving the direct configuration check to the leader path, all five exhaustive scenarios cited in the paper reproduced the distinct-state counts below. The three-minute simulation reruns reported 6,103,969, 5,304,877, 4,822,674, and 4,329,532 state visits for 3, 5, 7, and 9 replicas respectively, with no invariant violations. These counts come from the last progress report of each rerun.

The [additional reruns](runs/README.md#additional-reruns-with-the-leader-only-configuration-check) completed three exhaustive checks and two stress simulations. Three larger searches reached their original time limits with states still queued. TLC reported no invariant violations in these eight reruns.

### Completed exhaustive checks

TLC emptied the queue and reported no invariant violations in each search.

- **Cross-configuration write with failover** (3 replicas, 2 rounds) — **594,953 distinct states** in 18 seconds. The read quorum shrinks from 3 to 2 while a write is pending, with different acceptance, commitment, crash, recovery, and reply interleavings. [Scenario](runs/cross-config/CrossConfigInterleavings.tla) · [Configuration](runs/cross-config/CrossConfig.cfg) · [Log](runs/cross-config/CrossConfig.txt)
- **Read spanning two failovers** (3 replicas, 3 rounds) — **418,617 distinct states** in 12 seconds. The read starts in round 1 and completes after the second failover. [Scenario](runs/two-failovers/FailoverStudy.tla) · [Configuration](runs/two-failovers/TwoFailovers.cfg) · [Log](runs/two-failovers/TwoFailovers.txt)
- **Successive quorum changes** (5 replicas, 1 round) — the read quorum alternates between 4 and 3. After the last change commits, the read starts at a replica that still knows only the original configuration. [Scenario](runs/quorum-changes/SuccessiveChanges.tla)
  - **Two changes** — 316,480 distinct states in 10 seconds. [Configuration](runs/quorum-changes/Changes2.cfg) · [Log](runs/quorum-changes/Changes2.txt)
  - **Three changes** — 2,254,656 distinct states in 63 seconds. [Configuration](runs/quorum-changes/Changes3.cfg) · [Log](runs/quorum-changes/Changes3.txt)
  - **Four changes** — 741,536 distinct states in 22 seconds. [Configuration](runs/quorum-changes/Changes4.cfg) · [Log](runs/quorum-changes/Changes4.txt)

### Sampled simulation

Each run used one worker for three minutes, with a trace depth limit of 120, four slots, four rounds, and up to two sequential reads. TLC reported no invariant violations. Counts are state visits from the last progress report and include repeat visits.

- **3 replicas** — 10,041,787 visits. [Configuration](runs/simulation/Replicas3.cfg) · [Log](runs/simulation/Replicas3.txt)
- **5 replicas** — 8,701,876 visits. [Configuration](runs/simulation/Replicas5.cfg) · [Log](runs/simulation/Replicas5.txt)
- **7 replicas** — 8,055,077 visits. [Configuration](runs/simulation/Replicas7.cfg) · [Log](runs/simulation/Replicas7.txt)
- **9 replicas** — 7,266,506 visits. [Configuration](runs/simulation/Replicas9.cfg) · [Log](runs/simulation/Replicas9.txt)

## Model scope

- **What TLC checks.** [`ReadSafety`](AutoQ.tla#L195) checks the prefix returned by either the rinse or the leader fast path. [`LeanChecks.tla`](LeanChecks.tla) also checks that a successful rinse confirms the exact configuration and verifies configuration discovery and the two return-path bounds that appear in Lean.
- **Quorums.** The model uses a fixed replica set and minimal intersecting steady-state quorum pairs, with write width `N - r + 1` for read width `r`. The paper and Lean allow all pairs with `r + w > N`.
- **Backend.** The model assumes safe recovery of the chosen log, abstracts same-ballot handoff as an atomic step, and uses global commitment state to activate quorum configurations. It permits one read in flight at a time. Message delivery, state-machine execution, Rust refinement, and liveness are outside these checks.

See the [model notes](README.txt) for individual regressions, backend assumptions, and historical validation. The [run archive](runs/README.md) also records the two completed baseline searches and the three exhaustive searches stopped with states still queued.
