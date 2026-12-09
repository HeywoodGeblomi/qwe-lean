#!/bin/bash
# runcut.sh tag n k d w j timeout cutjson
set -u; cd /workspace/qwe-frontier
SUF=${LC:+_lc}; R=results/cut_$1$SUF; T=/tmp/qwe-frontier-scratch/cut_$1$SUF; mkdir -p $R $T; B=$T/c; S=$R/c
echo "$8" > $S.cut.json
venv/bin/python tools/satsplit_cut.py $2 $3 $4 $5 $6 $B.cnf "$8" > $S.gen.log 2>&1; cp $B.cnf.vars.json $S.vars.json
s0=$(date +%s); timeout $7 tools/cadical/build/cadical -q $B.cnf $B.drat > $B.log 2>&1; rc=$?; s1=$(date +%s)
if [ $rc = 20 ]; then
  timeout $((3*$7)) tools/drat-trim/drat-trim $B.cnf $B.drat -t $((3*$7)) > $S.drattrim.log 2>&1
  echo "UNSAT solve_s=$((s1-s0)) drat_verified=$(grep -c 's VERIFIED' $S.drattrim.log) cnf_sha256=$(sha256sum $B.cnf|cut -c1-16)" > $S.status
elif [ $rc = 10 ]; then cp $B.log $S.model.log; echo "SAT solve_s=$((s1-s0))" > $S.status; venv/bin/python tools/decode.py $S >> $S.status
else echo "TIMEOUT rc=$rc solve_s=$((s1-s0))" > $S.status; fi
rm -f $B.drat
