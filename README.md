# Maximum Purity of Absolutely Separable and Absolutely PPT States in $4 \otimes n$ Systems

Companion manuscript, exact integer/rational verification scripts, and Lean 4 formalization for:

> **Max Ma**, *Maximum Purity of Absolutely Separable and Absolutely PPT States in $4 \otimes n$ Systems and Sharp Low-Dimensional Thresholds* (Department of Chemical and Physical Sciences, University of Toronto Mississauga).

## Main Results

Building on Ahiable, Kothakonda, and Winter ([arXiv:2608.03390](https://arxiv.org/abs/2608.03390)) and Tran ([arXiv:2611.01306](https://arxiv.org/abs/2611.01306), [arXiv:2611.01492](https://arxiv.org/abs/2611.01492)), this repository certifies three results on the inscribed-polytope purity conjecture:

| Theorem | Result | Verification |
| :--- | :--- | :--- |
| **Theorem 1** ($4 \otimes n$) | Exact maximum purity and unique maximizing ordered spectrum of $\mathrm{APPT}_{4,n}$ and $\mathrm{ASEP}_{4,n}$ for **all $n \ge 4$**, via four explicit integer cuts $(1,1,0,0)$, $(1,1,1,1)$, $(9,9,2,0)$, $(11,9,6,1)$ (225 compressed rays). | **Lean 4.19.0 / Mathlib v4.19.0** (zero `sorry`, standard axioms only) + exact Python (`fractions.Fraction`) |
| **Theorem 2** ($5 \otimes n$) | Lowers the central maximum & uniqueness threshold from $n \ge 41$ down to **all $n \ge 25$**, via three $0/1$ cuts (750 compressed rays), an explicit $-18 < 0$ PSD exclusion at $n = 25$, and 749 strict quadratic certificates for $n \ge 26$. | Exact zero-dependency Python (`python/theorem2.py`) |
| **Theorem 3** ($m = 10$ sharp) | Proves Tran's $p = 1$ three-level boundary family yields **no counterexample for any $3 \le m \le 9$ and any $n \ge m, t > 1$** ($195{,}810$ finite triples + 12 unbounded parity progressions), establishing $m = 10$ as the sharp minimal local dimension within that family. | Exact integer Bernstein & Newton-difference Python (`python/theorem3.py`) |

## Repository Structure

```text
.
├── manuscript/
│   ├── main.tex          # Full LaTeX manuscript (arXiv quant-ph style)
│   └── refs.bib          # Bibliography
├── repo/
│   ├── verify.py         # One-command exact Python recomputation & diff check
│   ├── BUILD-REPORT.txt  # Lean 4.19.0 build & transitive axiom audit log
│   ├── APPT.lean         # Top-level Lean 4 module & automated axiom guard
│   ├── APPT/             # Lean 4 formalization of Theorem 1
│   ├── python/           # Standalone exact integer/rational verifiers
│   └── data/             # Exact JSON certificates
└── papers/               # Reference arXiv PDFs (excluded from git before publishing)
```

## Quick Reproduction

### 1. Exact Python Certificates (No external packages required; Python 3.10+)

```bash
cd repo
python verify.py
```

Expected output:

```text
PASS: 225 independently enumerated rays, 34104 lifted vertices, 448 strict polynomial certificates.
PASS m=5: n=25 PSD exclusion; 749 strict polynomial certificates for every n>=26.
PASS Bernstein: 195810 triples and 12 infinite progressions at m=4..9; qutrit base case; positive m=10 control.
PASS: all three regenerated certificates equal the distributed JSON.
```

### 2. Lean 4 Formalization (Lean 4.19.0 + Mathlib v4.19.0)

```bash
cd repo
lake exe cache get
lake build
```

The final build target runs `Lean.collectAxioms` over all 14 public declarations and fails if any axiom outside `{propext, Classical.choice, Quot.sound}` is introduced.

### 3. Compiling the Manuscript

Upload `manuscript/main.tex` and `manuscript/refs.bib` to Overleaf (or run `pdflatex main && bibtex main && pdflatex main && pdflatex main` locally).
