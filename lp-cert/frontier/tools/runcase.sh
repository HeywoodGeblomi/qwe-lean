#!/bin/bash
# runcase.sh n k d w j timeout_s : CNF/DRAT scratch in /tmp, small status in results/
set -u
cd /workspace/qwe-frontier
SUF=${LC:+_lc}; R=results/split_$1_$2_$3_$4$SUF; T=/tmp/qwe-frontier-scratch/split_$1_$2_$3_$4$SUF; mkdir -p $R $T; B=$T/j$5; S=$R/j$5
venv/bin/python tools/satsplit.py $1 $2 $3 $4 $5 $B.cnf > $S.gen.log 2>&1
cp $B.cnf.vars.json $S.vars.json
s0=$(date +%s); timeout $6 tools/cadical/build/cadical -q $B.cnf $B.drat > $B.log 2>&1; rc=$?; s1=$(date +%s)
if [ $rc = 20 ]; then
  timeout $((3*$6)) tools/drat-trim/drat-trim $B.cnf $B.drat -t $((3*$6)) > $S.drattrim.log 2>&1
  v=$(grep -c "s VERIFIED" $S.drattrim.log)
  echo "UNSAT solve_s=$((s1-s0)) drat_verified=$v cnf_sha256=$(sha256sum $B.cnf|cut -c1-16)" > $S.status
elif [ $rc = 10 ]; then
  cp $B.log $S.model.log; echo "SAT solve_s=$((s1-s0))" > $S.status; venv/bin/python tools/decode.py $S >> $S.status
else echo "TIMEOUT rc=$rc solve_s=$((s1-s0))" > $S.status; fi
rm -f $B.drat
