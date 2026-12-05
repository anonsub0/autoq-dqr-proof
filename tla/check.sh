#!/bin/sh
set -eu
cd "$(dirname "$0")"
for config in LeanSmoke LeanTwoSlots HandoffChecks MaxRoundChecks Replacement PaperChecks RecoveryCommitted RecoveryUnlearned RoundFirstChecks NoRoundCheck NoBallotCheck NoMaxRoundCheck; do
  status=0
  ./run.sh "$config.cfg" > "$config.log" 2>&1 || status=$?
  case "$config" in
    NoRoundCheck|NoBallotCheck|NoMaxRoundCheck)
      if [ "$status" -eq 0 ] || ! grep -q 'Invariant ReadSafety is violated' "$config.log"; then
        printf 'FAIL: %s did not produce the expected safety counterexample. See %s.log\n' "$config" "$config" >&2
        exit 1
      fi
      printf 'PASS: %s exposes the expected unsafe read.\n' "$config" ;;
    *)
      if [ "$status" -ne 0 ] || ! grep -q 'Model checking completed. No error has been found.' "$config.log"; then
        printf 'FAIL: %s. See %s.log\n' "$config" "$config" >&2
        exit 1
      fi
      printf 'PASS: %s completed exhaustive exploration.\n' "$config" ;;
  esac
done
