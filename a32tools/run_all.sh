#!/bin/bash
# Reproduces all results. usage: A32DATA=/path/to/a32-12-15-641 ./a32tools/run_all.sh
# Logs to runlogs/ (not committed). Long: ~10 min on an 8-core box.
set -u
cd "$(dirname "$0")/.."
D=${A32DATA:?set A32DATA to a clone of HeywoodGeblomi/a32-12-15-641}
mkdir -p runlogs
L=runlogs/rerun.log
{ echo "== start $(date) nproc=$(nproc) load=$(cut -d' ' -f1-3 /proc/loadavg)"; } >> $L
lake build a32check > runlogs/exe_build.log 2>&1 || { echo "exe build failed" >> $L; exit 1; }
for f in best646.txt codes_646/ktl5k3_7_k646.txt codes_646/r2l5k3_9_k646.txt codes_646/r2l5k3_10_k646.txt \
         codes_646/r2l5k3_11_k646.txt contrib/test-e/te_646_a.txt contrib/test-e/te_646_b.txt; do
  for r in 0 4; do
    echo "$(date +%T) load=$(cut -d' ' -f1 /proc/loadavg) $(nice .lake/build/bin/a32check $D/$f $r 2>&1)" >> $L
  done
done
for r in 5 6 7; do
  echo "$(date +%T) load=$(cut -d' ' -f1 /proc/loadavg) $(nice .lake/build/bin/a32check $D/best646.txt $r pool 2>&1) (best646, r=$r)" >> $L
done
for m in best646 ktl5k3_7 r2l5k3_9 r2l5k3_10 r2l5k3_11 te646a te646b Negative; do
  s=$(date +%s); nice lake build A32Certs.$m > runlogs/cert_$m.log 2>&1; ec=$?
  echo "$(date +%T) load=$(cut -d' ' -f1 /proc/loadavg) lake build A32Certs.$m exit=$ec $(( $(date +%s)-s ))s" >> $L
done
s=$(date +%s); nice lake build QWE.Pruning.A32Sound QWE.Pruning.A32Results > runlogs/results_build.log 2>&1; ec=$?
echo "$(date +%T) lake build A32Sound A32Results exit=$ec $(( $(date +%s)-s ))s" >> $L
source a32tools/env.sh 2>/dev/null
lake env lean a32tools/AxiomsResults.lean > runlogs/axioms.log 2>&1
echo "== DONE $(date)" >> $L
