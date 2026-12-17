# Certified Upper Bound $C_{30} < 128971/10000 = 12.8971$ for $1324$-Avoiding Permutations

**Author:** Sonny  
**Date:** 17 December 2026  
**Problem:** Tao Optimization Problems Row 30a (Stanley-Wilf limit $C_{30} = \lim_{n \to \infty} |\mathrm{Av}_n(1324)|^{1/n}$)  
**Result:** $C_{30} < 128971/10000 = 12.8971$ (`[PROVED, COMPUTED]`), certified via $(M_{\mathrm{hi}}^{12} K_{\mathrm{hi}}^{14})^{1/13} = 12.897072017\ldots < 12.8971$.

## Overview

This repository contains the self-contained mathematical proof (`PROOF.md`), exact zero-float JSON certificate (`cert_30a_ub.json`, `8.3 KB`), certificate generator (`gen_cert_30a_ub.c`), two independent zero-float verifiers (`verify_30a_ub.c` and `verify_30a_ub.py`), and 12-case adversarial negative control suite (`test_negative_controls.py`).

### Method

Replacing the per-word maximum and separate outer Collatz-Wielandt step with a **Joint $L^7(u, v)$ Block-Minkowski Perron-Frobenius operator** at $(x, y) = (157/200, 113/125)$, $r_0 = 42444723/10^8$, $M_{\mathrm{hi}} = 592954443/10^8$, $K_{\mathrm{hi}} = 116829/50000$, window $L = 9$ (`512` states), and block depth $s = 12$ (`12,285` prefix recursion nodes) certifies $C_{30} < 128971/10000$ via `6,289,920` exact strict integer prefix inequalities and `1,024` strict inner splitting inequalities.

Certificate SHA-256 (`cert_30a_ub.json`):
`34cb3fcd6f4d06c86ea50fef0bd277b139a7565e76f5e504c6eae5509b665534`

## Reproduction

Requires `gcc` and `python3` (standard library only, zero external dependencies).

```bash
# 1. Verify file integrity
sha256sum -c SHA256SUMS.txt

# 2. Build and run Verifier 1 (standalone zero-float ISO C99, zero -lm, ~18s)
gcc -std=c99 -O3 -Wall -Wextra -Werror verify_30a_ub.c -o verify_30a_ub
./verify_30a_ub cert_30a_ub.json

# 3. Run Verifier 2 (pure-Python stdlib exact int/Fraction + exhaustive n <= 7 check, ~2 min)
python3 -O verify_30a_ub.py cert_30a_ub.json

# 4. Run 12 adversarial negative controls on both verifiers
python3 test_negative_controls.py
```

## Upstream Attribution

This work builds on the progression of upper bounds for $1324$-avoiding permutations: M. Bona (2004, 2014a, 2014b), A. Claesson, V. Jelinek, and E. Steingrimsson (2012), D. Bevan, R. Brignall, A. Elvey Price, and J. Pantone (2017), R. Brignall (2026), R. Iqbal (`[Iqb2026t]`, 2026), L. Franco (`[Fra2026d]`, 2026), Q. Gu (`[Gu2026]`, 2026), R. R. Kawane (`[Kaw2026-30a]`, 2026), and D. Wright (`[NW2026-30a]`, 2026).

## License

MIT License (see `LICENSE`).
