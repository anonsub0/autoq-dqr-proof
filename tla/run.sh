#!/bin/sh
set -eu
cd "$(dirname "$0")"
config=${1:-Smoke.cfg}
if [ "$#" -gt 0 ]; then shift; fi
case "$config" in
  MaxRoundChecks.cfg|NoMaxRoundCheck.cfg) module=MaxRoundChecks.tla ;;
  HandoffChecks.cfg) module=HandoffChecks.tla ;;
  LeanSmoke.cfg|LeanTwoSlots.cfg|LeanRecovery.cfg|LeanStress.cfg) module=LeanChecks.tla ;;
  RecoveryCommitted.cfg|RecoveryUnlearned.cfg) module=RecoveryChecks.tla ;;
  RoundFirstChecks.cfg) module=RoundFirstChecks.tla ;;
  PaperChecks.cfg) module=PaperChecks.tla ;;
  Replacement.cfg|NoBallotCheck.cfg) module=Replacement.tla ;;
  Smoke.cfg|AutoQ.cfg|Stress.cfg|NoRoundCheck.cfg) module=AutoQ.tla ;;
  *) printf 'Unknown configuration: %s\n' "$config" >&2; exit 2 ;;
esac
jar=${TLA2TOOLS:-"$PWD/tla2tools.jar"}
if [ ! -f "$jar" ]; then
  printf 'Set TLA2TOOLS to the absolute path of tla2tools.jar; see README.md.\n' >&2
  exit 2
fi
java_cmd=${AUTOQ_JAVA:-java}
if [ -z "${AUTOQ_JAVA:-}" ] && [ -x /usr/libexec/java_home ]; then
  java_home=$(/usr/libexec/java_home -v 17 2>/dev/null || true)
  if [ -n "$java_home" ] && [ -x "$java_home/bin/java" ]; then
    java_cmd="$java_home/bin/java"
  fi
fi
exec "$java_cmd" -XX:+UseParallelGC "-Xmx${TLC_HEAP:-2g}" -cp "$jar" \
  tlc2.TLC -workers "${TLC_WORKERS:-2}" "$@" -config "$config" "$module"
