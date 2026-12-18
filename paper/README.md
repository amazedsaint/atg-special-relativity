# Recovering spacetime curvature from relay triangles in five observer frames

**Anoop Madhusudanan** · Preprint · 17 December 2026

[Read the paper](relay-curvature.pdf) · [LaTeX source](relay-curvature.tex) · [Lean audit](lean/verification/lean.log) · [Numerical results](lean/verification/experiments.txt)

In flat spacetime the largest relay triangle measures the time between two events. In a curved neighborhood, keep the plane fixed and shrink the triangle. Comparing its perimeter with the distances from the center to its vertices lets an observer estimate the sectional curvature of that plane.

How many observers must compare notes? Sections 4 and 5 prove that four rest spaces always miss some curvature, even with every spatial plane available. Five suffice exactly when their velocities affinely span three-dimensional space and no three lie on a line. Table 1 gives a set of twenty scalar limits that works. Estimating each limit requires measurements at multiple scales.

The result assumes a smooth Lorentzian geometry and calibrated observers. The score comes from the planar shared-index bound in arithmetic tensor geometry. Its use with intrinsic distances is a modeling choice. Section 8 explains why reconstructing curvature still leaves the law coupling it to matter open.

## What Lean checks

The [audit](lean/Audit.lean) covers 26 theorems in a separate Lean project. The [flat-space derivation](../README.md) has its own project at the repository root.

| Paper | Formal check |
| --- | --- |
| §§3–4 | [Limit.lean](lean/RelayGR/Limit.lean) derives the normalized limit from chord asymptotics and checks the Einstein tensor contraction. |
| §§4–5 | [Blind.lean](lean/RelayGR/Blind.lean) constructs an invisible tensor for four frames and checks the polynomial step for the fifth. |
| §6 | [Planes.lean](lean/RelayGR/Planes.lean) checks every row of the inverse over the reals. |
| §§7–8 | [FLRW.lean](lean/RelayGR/FLRW.lean) checks the explicit cosmologies and the derivative identities given the propagation laws. |

The paper supplies the differential geometry, the remaining steps of the five-frame classification and the argument for an arbitrary finite sampling schedule. These parts have written proofs. The Python checks use synthetic data.

## Reproduction

From the repository root, run the following with Python 3.10 or later. Both numerical scripts use the standard library.

```sh
cd paper/lean
python3 RelayGR/controls.py
python3 RelayGR/planes.py
```

The first script evaluates the constant-curvature examples and the two cosmologies. The second uses rational arithmetic to construct the design and predicts 196 additional readings for each of 20 basis tensors. It checks all 3,920 values using a separate four-index contraction.

With Git and elan installed, run the formal checks from the same `paper/lean` directory. The project pins Lean 4.34.1 and the mathlib revision. The checksum file covers the formal proof inputs. The verification script rebuilds the project and checks the axioms of every listed theorem before replaying the modules with `leanchecker`.

```sh
sha256sum -c verification/SHA256SUMS
lake exe cache get
python3 scripts/verify.py
```

To typeset the paper, run pdfLaTeX twice from the `paper` directory. The diagram and bibliography are included in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error relay-curvature.tex
pdflatex -interaction=nonstopmode -halt-on-error relay-curvature.tex
```
