#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

sha256sum -c SHA256SUMS
rm -rf .lake/build
python3 scripts/lean_gate.py \
  --root . \
  --module Erdos835 \
  --module Erdos835.Main \
  --module Erdos835.Witnesses \
  --theorem Erdos835.admissible_16_combined_obstructions \
  --theorem Erdos835.property_16_combined_obstructions \
  --theorem Erdos835.s15_16_32_irregular_10sets_ge \
  --theorem Erdos835.s15_16_32_casibus_mod7_congruence \
  --theorem Erdos835.s15_16_32_all_8sets_irregular \
  --theorem Erdos835.s15_16_32_all_12sets_irregular \
  --theorem Erdos835.s15_16_32_mod5_congruence \
  --theorem Erdos835.s15_16_32_every_8set_covered \
  --theorem Erdos835.simple_pairs_card_le_two \
  --theorem Erdos835.walsh_bFn_eq \
  --theorem Erdos835.G_fn_interchange \
  --theorem Erdos835.colorFixing_prime_order_dvd_and_fpf \
  --theorem Erdos835.autColoring_no_prime_gt_succ \
  --theorem Erdos835.autSteiner_universal_prime_gap \
  --theorem Erdos835.autColoring_universal_prime_gap \
  --theorem Erdos835.autSteiner_no_dihedral \
  --theorem Erdos835.autColoring_odd_order_of_four_dvd \
  --theorem Erdos835.colorPermHom_injective_of_pow_two \
  --theorem Erdos835.k16_autSteiner_prime_exclusions \
  --theorem Erdos835.k16_autColoring_prime_dvd_mem \
  --theorem Erdos835.k16_autColoring_unique_fix_card \
  --theorem Erdos835.k16_autColoring_no_sq_dvd \
  --theorem Erdos835.k16_autColoring_dvd_1785 \
  --theorem Erdos835.k16_autColoring_card_mem \
  --theorem Erdos835.k16_autColoring_card_le_21 \
  --theorem Erdos835.k16_autColoring_card21_nonabelian \
  --theorem Erdos835.k16_autColoring_exists_global_fixed_point \
  --theorem Erdos835.property_two \
  --theorem Erdos835.steiner_1_2_4_exists

for source in Erdos835/*.lean Erdos835.lean; do
  mod=${source%.lean}
  echo "Replaying ${mod//\//.}"
  lake env leanchecker "${mod//\//.}"
done
{
  echo 'import Erdos835'
  awk '$1 == "--theorem" {print "#print axioms", $2}' verify.sh
} | lake env lean --stdin

python3 -O experiments/check_n10_m2.py --self-test
python3 -O experiments/check_n10_m2.py
python3 -O experiments/probe_835_k16.py --self-test
python3 -O experiments/probe_835_k16.py
python3 -O experiments/probe_835_v2.py --self-test
python3 -O experiments/probe_835_v2.py

TMPBIN="$(mktemp -d)"
trap 'rm -rf "$TMPBIN"' EXIT
cc -O2 -Wall -Wextra -Werror experiments/dlx_erdos835.c -o "$TMPBIN/dlx_erdos835"
"$TMPBIN/dlx_erdos835" --self-test
cc -O2 -Wall -Wextra -Werror experiments/test_z17_starters.c -o "$TMPBIN/test_z17_starters"
"$TMPBIN/test_z17_starters" --self-test
"$TMPBIN/test_z17_starters"

bash gate0/verify.sh
