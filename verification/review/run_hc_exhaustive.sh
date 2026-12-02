#!/bin/sh
# Exhaustive computation of E(n), the maximum number of Hamilton cycles of a simple cubic graph on n vertices,
# with hc_exhaustive.c (base cases of the exact-maximum theorem).  Single core.  Job outputs go to out/;
# base_cases_audit.py then checks them (all jobs present, orbit sum = A003436, canonical count = Burnside count,
# maximum = 2^floor(n/3), no disagreement between the two Hamilton-cycle counts).
#
#   sh run_hc_exhaustive.sh small   n = 4, 6, ..., 18, both counts            (about 10 s)
#   sh run_hc_exhaustive.sh 20      n = 20, both counts, 12 jobs              (about 5 min)
#   sh run_hc_exhaustive.sh 22      n = 22, count (A) only, 11 jobs           (about 10 min)
#   sh run_hc_exhaustive.sh 22c     n = 22, both counts, 11 jobs              (about 3 hours)
# (times on one core of an Apple M2 Max)
#
# The runs summarised in hc_exhaustive_runs.txt are "small", "20" and "22".
set -e
cd "$(dirname "$0")"
cc -O2 -o hc_exhaustive hc_exhaustive.c
mkdir -p out
case "${1:-small}" in
  small) for n in 4 6 8 10 12 14 16 18; do ./hc_exhaustive $n 1 > out/n${n}_check.out; done ;;
  20)    for j in 0 1 2 3 4 5 6 7 8 9 10 11; do ./hc_exhaustive 20 1 $j 12 > out/n20c_job$j.out; done ;;
  22)    for j in 0 1 2 3 4 5 6 7 8 9 10; do ./hc_exhaustive 22 0 $j 11 > out/n22_job$j.out; done ;;
  22c)   for j in 0 1 2 3 4 5 6 7 8 9 10; do ./hc_exhaustive 22 1 $j 11 > out/n22c_job$j.out; done ;;
  *)     echo "usage: sh run_hc_exhaustive.sh [small|20|22|22c]"; exit 1 ;;
esac
python3 base_cases_audit.py out
