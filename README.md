# Logit Quantal Response Equilibria Beyond $2 \times m$ (v2)

**Uniform Finiteness, Exact Subclass Ceilings, Rectangular Island Splits, and Super-$3^n$ Multiplicity — Machine-Checked in Lean 4.36.0 + Mathlib**

[![CI](https://github.com/ivan-fr/nash-logit-qre-v2/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/nash-logit-qre-v2/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib-blue)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

---

## Overview

This repository accompanies the preprint [`paper/Logit_QRE_3x3_And_Beyond.pdf`](paper/Logit_QRE_3x3_And_Beyond.pdf) (18 pages, 3 quantitative vector figures) and provides a complete, zero-gap **Lean 4.36.0 + Mathlib** formalization (`LogitQRE2`: **11 library modules, 6,161 lines, 230 theorems/lemmas, 120 pure-kernel `rfl` Krawczyk boxes**) together with an independent zero-dependency pure-Python 256-bit interval-Krawczyk verifier (`verifier/verify_all.py`, **472 certified roots in 1.16 s**), resolving two open problems from [`nash-logit-qre`](https://doi.org/10.5281/zenodo.24872320) and advancing the $3 \times 3$ and $n \times n$ frontier:

| Pillar | Main Result | Formalization / Verification |
|---|---|---|
| **1. Zero-Dimensionality & Uniform Finiteness** | No finite $N$-player game ever admits a continuum of Logit QREs (Ax's theorem); uniform finiteness for all (including degenerate) $m \times n$ games; Bihan–Sottile bound $\mu_{\mathrm{QRE}}^{\mathrm{reg}}(3, 3) \le 215\,427$; 2-step bipartite Khovanskii–Rolle bound **$\mu_{\mathrm{QRE}}^{\mathrm{reg}}(3, 3) \le 20\,269$** (`20,271` self-contained). | Paper Sec. 2 + exact arithmetic check in `verifier/verify_all.py` |
| **2. Exact Subclass Ceilings** | Strategically zero-sum uniqueness (`#QRE = 1`, all $m \times n$, heterogeneous $\lambda_1, \lambda_2$); symmetric shifted Rank-1 ceiling `#QRE <= 2n - 1` (`5` in $3 \times 3$); asymmetric Rank-1 $3 \times 3$ **beats `5` with `7` QREs** (upper bound `8,081`); positive identity coordination $d I_n$ exact ceiling `#QRE <= 2^n - 1` (`7` in $3 \times 3$); full $3 \times 3$ diagonal sign-pattern classification (`7, 9, 9, 13`). | [`ZeroSumUnique.lean`](lean/LogitQRE2/ZeroSumUnique.lean), [`Rank1Exact.lean`](lean/LogitQRE2/Rank1Exact.lean), [`PosDiagExact.lean`](lean/LogitQRE2/PosDiagExact.lean), [`CertWitnesses.lean`](lean/LogitQRE2/CertWitnesses.lean) |
| **3. New $3 \times 3$ Topologies & 1-Round Strict Dominance $3^{n-1}$** | New globally non-degenerate `9 + 4 = 13`-QRE $3 \times 3$ topology (`#Nash = 5`, $\lambda = 1$, $3 \times 3$ corner lattice inside $p_0 > 0.95$); all-$n$ symmetric $n \times n$ games where action $0$ **strictly dominates all others for BOTH players in 1 round** (`#Nash = 1`) yet have **$\ge 3^{n-1}$ regular Logit QREs** (`9` in $3 \times 3$); apparent-contour shift identity `#QRE(A + c 1^T, B) = 1 + 2 N_-(c)` and Conjecture $\mu_{\mathrm{QRE}}(3, 3) = 13$. | [`StrictDomExp.lean`](lean/LogitQRE2/StrictDomExp.lean), [`CertWitnesses.lean`](lean/LogitQRE2/CertWitnesses.lean) |
| **4. Rectangular Island-Split Family** | $\mu_{\mathrm{QRE}}^{\mathrm{gen}}(n, n + 1) \ge 3^n - 2^n$: certified **`19` regular QREs in $3 \times 4$** (including a globally von Stengel non-degenerate unique-Nash `#Nash = 1` witness!) and **`65` regular QREs in $4 \times 5$**. | [`CertWitnesses.lean`](lean/LogitQRE2/CertWitnesses.lean) + `verifier/verify_all.py` |
| **5. Exponential Super-$3^n$ Breakthrough** | Slack-Pinned Block-Multiplicative Lifting + positive-feedback anti-identity blocks ($S(1) = 3, S(2) = 11, S(3) = 39, S(4) = 131$) proving unconditionally $\mu_{\mathrm{QRE}}^{\mathrm{gen}}(n, n) = \Omega(39^{n/3}) = \Omega(3.391211^n) \gg \Theta(3^n)$, strictly beating $3^n - 2^{n+1} + 2$ for every $n \ge 10$ (plus finite-$Z$ $5 \times 5$ lifted game certified with all `121/121` QREs). | [`CertBlocks.lean`](lean/LogitQRE2/CertBlocks.lean), [`Super3nLift.lean`](lean/LogitQRE2/Super3nLift.lean) |

All main Lean 4 theorems are bundled into `LogitQRE2.qre_v2_master_suite` in [`lean/LogitQRE2/Main.lean`](lean/LogitQRE2/Main.lean).

---

## Repository Structure

```text
nash-logit-qre-v2/
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Lake project configuration
│   ├── lake-manifest.json              # Pinned Mathlib dependency
│   ├── LogitQRE2.lean                  # Root library import
│   ├── CheckAxioms.lean                # Automated #print axioms audit (31 theorems)
│   └── LogitQRE2/
│       ├── Basic.lean                  # Core definitions, regularity, Jeffreys divergence
│       ├── ZeroSumUnique.lean          # Exact uniqueness for strategically zero-sum games
│       ├── Rank1Exact.lean             # Exact <= 2n - 1 ceiling for symmetric Rank-1 games
│       ├── PosDiagExact.lean           # Exact <= 2^n - 1 ceiling for positive coordination d I_n
│       ├── IntervalExp.lean            # Pure-kernel 2^64 outward-rounded interval exp/softmax
│       ├── KrawczykQRE.lean            # Pure-kernel Krawczyk certifier (normalized & unnormalized)
│       ├── CertBlocks.lean             # Pure-kernel rfl proofs of S(1)=3, S(2)=11, S(3)=39
│       ├── CertWitnesses.lean          # Pure-kernel rfl proofs of 13, 9, 7, 19, 19 QRE witnesses
│       ├── Super3nLift.lean            # Slack-pinned lifting & super-3^n theorem for all n >= 10
│       ├── StrictDomExp.lean           # All-n 1-round strict dominance 3^(n-1) theorem
│       └── Main.lean                   # Master suite theorem qre_v2_master_suite
├── verifier/
│   └── verify_all.py                   # Standalone zero-dependency 256-bit verifier (472 roots, 1.16 s)
├── paper/
│   ├── Logit_QRE_3x3_And_Beyond.tex    # Pure 7-bit ASCII AMS LaTeX source
│   ├── Logit_QRE_3x3_And_Beyond.pdf    # Compiled 18-page PDF manuscript
│   ├── generate_figures.py             # Standalone NumPy+Matplotlib vector figure script
│   └── figures/                        # 3 quantitative mathematical vector PDF figures
├── .github/workflows/ci.yml            # Continuous Integration (Lean 4 + Verifier + Paper)
├── CITATION.cff
└── LICENSE
```

---

## Verification & Reproducibility

### 1. Lean 4.36.0 Kernel Verification & Axiom Audit (~1 min local build)

```bash
cd lean
lake exe cache get
lake build LogitQRE2
lake env lean CheckAxioms.lean
```

- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**, **zero `bv_decide`**.
- Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

### 2. Independent Zero-Dependency Pure-Python Verifier (1.16 s, stdlib only)

```bash
python3 verifier/verify_all.py
```

### 3. Rebuilding the Manuscript

```bash
cd paper
tectonic -X compile Logit_QRE_3x3_And_Beyond.tex
```

---

## Citation

If you use this work, please cite [`CITATION.cff`](CITATION.cff) or:

```bibtex
@misc{Besevic2026QREV2,
  author       = {Be\v{s}evi\'{c}, Ivan},
  title        = {Uniform Finiteness, Exact Subclass Ceilings, Rectangular Island Splits, and Super-$3^n$ Multiplicity for Logit Quantal Response Equilibria},
  year         = {2026},
  howpublished = {\url{https://github.com/ivan-fr/nash-logit-qre-v2}},
  note         = {Independent Researcher, ORCID: 0009-0004-4124-1465}
}
```
