# Reproduce the December 3–4 TLC runs

## Additional reruns with the leader-only configuration check

These December 4–5 reruns used TLC 2.19 and Java 17.0.12. The leader fast path checks the configuration directly, and a successful rinse confirms it through the target's committed prefix. TLC reported no invariant violations.

**Completed exhaustive checks**

- Plain Failover — 15,425 distinct states. [Log](leader-only-config-check/PlainFailover.txt)
- Broad Baseline — 761,008 distinct states. [Log](leader-only-config-check/Baseline.txt)
- Smoke — 605,044 distinct states. [Log](leader-only-config-check/Smoke.txt)

**Completed simulations**

- Stress, seed 42 — 10,000 traces, depth limit 100, 2,267,461 state visits. [Log](leader-only-config-check/Stress.txt)
- LeanStress, seed 43 — 10,000 traces, depth limit 100, 2,267,032 state visits. [Log](leader-only-config-check/LeanStress.txt)

**Searches stopped with states still queued**

- Broad Two Rounds, 60 minutes — 106,381,852 distinct states and 14,807,465 queued. [Log](leader-only-config-check/TwoRounds.txt)
- Scaled Cross-Configuration Failover, 15 minutes — 30,646,399 distinct states and 22,768,492 queued. [Log](leader-only-config-check/ScaledCrossConfig.txt)
- Scaled Plain Failover, 15 minutes — 28,003,280 distinct states and 17,366,915 queued. [Log](leader-only-config-check/ScaledPlainFailover.txt)

The time-limited counts come from each run's last progress report. The reruns used two workers, the archived configurations and seeds, and a 1,500 MB Java heap for the five searches listed below. Smoke and the simulations used the defaults in `run.sh`.

The revised shared model digests are:

```text
be16b32982b20ec006884ade6224f856a4bea353911f79f372a17220cea15891  AutoQ.tla
fbe4782bc8def196352262d21f94830da690f55582e2347aa8491b31b1efe716  LeanChecks.tla
```

## Original run commands and results

Run the commands below from the parent `tla` directory after the [TLC setup](../README.md#run-a-quick-check). They use the scenario sources and configurations from the original runs with the current shared modules. The archived runs predate the change that derives configuration confirmation from the rinse. The original logs are stored as text with machine-local paths and process IDs removed.

```sh
tlc() {
  "${AUTOQ_JAVA:-java}" -XX:+UseParallelGC "-Xmx${TLC_HEAP:-1500m}" \
    -cp "${TLA2TOOLS:-$PWD/tla2tools.jar}" tlc2.TLC "$@"
}
```

Set `AUTOQ_JAVA` if `java` on your PATH is older than Java 17. The archived runs used Java 17.0.12 and TLC 2.19 (revision `5a47802`).

The archived shared model files have these SHA-256 digests.

```text
3c3af77439c6b4db7db1118a9c4caf62dae000606ce8b214f1f12ecd37791d00  AutoQ.tla
70543ef8ffc85e9579b9cfa7bd88352c408b0011cc9d612ea70927f610a19a65  LeanChecks.tla
```

## Completed exhaustive checks

Each command should report no error and an empty queue. Compare the distinct-state count with the [paper results](../README.md#completed-exhaustive-checks). The `-workers`, `-fp`, and `-seed` options follow the recorded runs.

```sh
tlc -workers 2 -fp 53 -seed -6925293600898113495 -config runs/cross-config/CrossConfig.cfg runs/cross-config/CrossConfigInterleavings.tla
tlc -workers 2 -fp 122 -seed 1363796946201759900 -config runs/two-failovers/TwoFailovers.cfg runs/two-failovers/FailoverStudy.tla
tlc -workers 4 -fp 87 -seed -1112522294240082014 -config runs/quorum-changes/Changes2.cfg runs/quorum-changes/SuccessiveChanges.tla
tlc -workers 4 -fp 22 -seed 8876889387284248340 -config runs/quorum-changes/Changes3.cfg runs/quorum-changes/SuccessiveChanges.tla
tlc -workers 4 -fp 107 -seed -8439247540260196829 -config runs/quorum-changes/Changes4.cfg runs/quorum-changes/SuccessiveChanges.tla
```

Two additional searches also completed without invariant violations.

- **Plain failover** (3 replicas, 2 rounds) — 15,425 distinct states in 1 second. The read quorum is two, with one write and one read. Separate reachability runs witnessed both return paths in this scenario and in the two-failover scenario. [Configuration](plain-failover/PlainFailover.cfg) · [Log](plain-failover/PlainFailover.txt)
- **Broad baseline** (3 replicas, 1 round) — 761,008 distinct states in 23 seconds, with one log slot and one read. [Configuration](broad/Baseline.cfg) · [Log](broad/Baseline.txt)

```sh
tlc -workers 2 -fp 56 -seed 3245845963300421607 -config runs/plain-failover/PlainFailover.cfg runs/plain-failover/FailoverStudy.tla
TLC_HEAP=2g tlc -workers 2 -fp 1 -seed 43 -config runs/broad/Baseline.cfg LeanChecks.tla
```

## Sampled simulation

Run each command for three minutes. The seed is 43 plus the replica count. State visits at a fixed time depend on throughput and the progress reporting interval.

```sh
TLC_HEAP=1g tlc -workers 1 -simulate -depth 120 -seed 46 -config runs/simulation/Replicas3.cfg LeanChecks.tla
TLC_HEAP=1g tlc -workers 1 -simulate -depth 120 -seed 48 -config runs/simulation/Replicas5.cfg LeanChecks.tla
TLC_HEAP=1g tlc -workers 1 -simulate -depth 120 -seed 50 -config runs/simulation/Replicas7.cfg LeanChecks.tla
TLC_HEAP=1g tlc -workers 1 -simulate -depth 120 -seed 52 -config runs/simulation/Replicas9.cfg LeanChecks.tla
```

## Exhaustive searches stopped at the time limit

TLC reported no invariant violations before cutoff. All three searches still had states queued at their last progress report.

- **3 replicas, 2 rounds, 1 slot** — 60 minutes, 120,903,355 distinct states found, 7,481,443 queued. TLC checkpointed every 10 minutes and completed its last checkpoint at 50 minutes. [Configuration](broad/TwoRounds.cfg) · [Log](broad/TwoRounds.txt)
- **5 replicas, 3 rounds, cross-configuration failover** — 15 minutes, 32,811,148 distinct states found, 24,251,381 queued. Two slots and one read, with a read-quorum change from 4 to 3. [Configuration](scaled-cross-config/CrossConfig.cfg) · [Log](scaled-cross-config/CrossConfig.txt)
- **5 replicas, 3 rounds, plain failover** — 15 minutes, 30,763,988 distinct states found, 18,917,586 queued. One write and one read, with reads allowed after recovery. [Configuration](scaled-plain-failover/PlainFailover.cfg) · [Log](scaled-plain-failover/PlainFailover.txt)

```sh
tlc -workers 2 -fp 41 -seed 2178072305331202591 -checkpoint 10 -config runs/broad/TwoRounds.cfg LeanChecks.tla
tlc -workers 2 -fp 16 -seed 1653808534682695280 -config runs/scaled-cross-config/CrossConfig.cfg runs/scaled-cross-config/CrossConfigInterleavings.tla
tlc -workers 2 -fp 83 -seed -106218498112765263 -config runs/scaled-plain-failover/PlainFailover.cfg runs/scaled-plain-failover/PlainFailoverInterleavings.tla
```
