#!/usr/bin/env python3
"""
Adversarial Negative-Control Suite for Tao Row 30a Upper Bound Verifiers.

Author: Sonny
Runs 12 distinct planted-fault certificates against BOTH:
  1. Standalone ISO C99 zero-float verifier (./verify_30a_ub)
  2. Independent pure-Python stdlib zero-float verifier (python3 -O verify_30a_ub.py --skip-small-n)

Every planted fault MUST be rejected with a nonzero exit code by BOTH verifiers.
"""

import copy
import json
import os
import subprocess
import sys
import tempfile


def run_verifier(cmd):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return proc.returncode, proc.stdout.strip(), proc.stderr.strip()


def build_faults(raw_text, cert_obj):
    faults = []

    # 1. JSON float literal injection
    faults.append(("01_float_literal", raw_text.replace("[157, 200]", "[157.0, 200]", 1)))

    # 2. Scientific notation injection
    faults.append(("02_sci_notation", raw_text.replace("[157, 200]", "[157e0, 200]", 1)))

    # 3. Zero entry in H0
    c = copy.deepcopy(cert_obj)
    c["H0"][0] = 0
    faults.append(("03_zero_H0", json.dumps(c)))

    # 4. Negative entry in H1
    c = copy.deepcopy(cert_obj)
    c["H1"][3] = -5
    faults.append(("04_neg_H1", json.dumps(c)))

    # 5. Wrong H0 array length
    c = copy.deepcopy(cert_obj)
    c["H0"] = c["H0"][:-1]
    faults.append(("05_wrong_H0_len", json.dumps(c)))

    # 6. Shrink H0[0] by 2% (violates strict inner H0 inequality)
    c = copy.deepcopy(cert_obj)
    c["H0"][0] = (c["H0"][0] * 98) // 100
    faults.append(("06_shrink_H0", json.dumps(c)))

    # 7. Shrink H1[0] by 2% (violates strict inner H1 inequality)
    c = copy.deepcopy(cert_obj)
    c["H1"][0] = (c["H1"][0] * 98) // 100
    faults.append(("07_shrink_H1", json.dumps(c)))

    # 8. Lower K_hi below true spectral radius (violates inner contraction)
    c = copy.deepcopy(cert_obj)
    c["K_hi"] = [2330, 1000]
    faults.append(("08_low_K_hi", json.dumps(c)))

    # 9. Lower M_hi below P(r0)/r0 (violates domino singularity inequality)
    c = copy.deepcopy(cert_obj)
    c["M_hi"] = [592954442, 100000000]
    faults.append(("09_low_M_hi", json.dumps(c)))

    # 10. r0^2 >= x*y (violates domino positivity condition)
    c = copy.deepcopy(cert_obj)
    c["r0"] = [9, 10]
    faults.append(("10_r0_too_large", json.dumps(c)))

    # 11. Lower C_hi below (M_hi^12 * K_hi^14)^(1/13) (violates Holder bound)
    c = copy.deepcopy(cert_obj)
    c["C_hi"] = [12890, 1000]
    faults.append(("11_low_C_hi", json.dumps(c)))

    # 12. Perturb r0 so r0^2 < x*y holds but P(r0) > M_hi * r0
    c = copy.deepcopy(cert_obj)
    c["r0"] = [42000000, 100000000]
    faults.append(("12_r0_bad_root", json.dumps(c)))

    return faults


def main():
    if len(sys.argv) < 2:
        sys.stderr.write("Usage: test_negative_controls.py <cert_30a_ub.json>\n")
        raise SystemExit(2)

    cert_path = sys.argv[1]
    with open(cert_path, "r", encoding="utf-8") as f:
        raw_text = f.read()
    cert_obj = json.loads(raw_text)

    faults = build_faults(raw_text, cert_obj)
    c_passed = 0
    py_passed = 0
    total = len(faults)

    with tempfile.TemporaryDirectory(prefix="neg_ctrl_30a_") as td:
        for name, payload in faults:
            fpath = os.path.join(td, name + ".json")
            with open(fpath, "w", encoding="utf-8") as wf:
                wf.write(payload)

            rc_c, _, err_c = run_verifier(["./verify_30a_ub", fpath])
            rc_py, _, err_py = run_verifier([sys.executable, "-O", "verify_30a_ub.py", "--skip-small-n", fpath])

            c_ok = rc_c != 0
            py_ok = rc_py != 0
            if c_ok:
                c_passed += 1
            if py_ok:
                py_passed += 1

            status = "PASS" if (c_ok and py_ok) else "FAIL"
            print(
                f"[{status}] {name:18s} | C99 rc={rc_c} ({err_c[:48]}) | PY rc={rc_py} ({err_py[:48]})"
            )

    print(f"\nSUMMARY: C99 rejected {c_passed}/{total}, Python rejected {py_passed}/{total}")
    if c_passed != total or py_passed != total:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
