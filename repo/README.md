# Exact APPT purity certificates

## Reproduce

Python 3.10 or later suffices for all three integer certificates. From the extracted directory run

```text
python verify.py
```

This recomputes each JSON file in a temporary directory and compares its contents with the distributed data. No Python packages are required.

The formal project pins Lean **4.19.0**, Mathlib **v4.19.0**, and the dependency revisions in `lake-manifest.json`. With the pinned toolchain installed, run

```text
lake exe cache get
lake build
```

The default target is `APPT`. Its final build step inspects the transitive axiom dependencies of the public theorems. It fails on any axiom outside Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The closed finite computations use kernel reduction. Python and an external solver are not in the Lean trust chain. To regenerate the integer tables and support proof source, run `python python/generate_lean.py` and rebuild.

## Theorem 1

* **Cuts.** `APPT.four_vectors` computes both sorted product lists and checks the coefficients of the four gap-coordinate forms on all 16 basis vectors.
* **Real cone.** `APPT.cone_complete` quantifies over an arbitrary real nonnegative 16-vector satisfying all four inequalities. Its conclusion is membership in `Hull`, the inductive set of finite nonnegative linear combinations of the listed rays.
* **Completeness argument.** Append the four cut slacks to a feasible vector. A nonzero augmented vector has positive coordinate sum. The kernel equations imply 13 disjunctions about positive coordinates (`feasible_hits`). A finite propositional certificate (`support_cover`) uses those disjunctions to find a listed ray whose positive support is contained in the vector's positive support. The ray satisfies the same four equations. Subtract the minimum of the ratios of the vector's coordinates to the positive ray coordinates. The residual is feasible and its positive support strictly decreases. Induction proves `augmented_complete`; projection gives `cone_complete`. This argument constructs a decomposition and applies to arbitrary real inputs.
* **Primitive extreme rays.** The first 16 coordinates in each row have gcd one. Different augmented supports are incomparable. A feasible vector supported on a listed ray therefore decomposes along that same ray only. `ray_extreme` certifies this extremality for a splitting into two arbitrary feasible augmented vectors.
* **Middle block.** `expanded_complete` restores any number of identical middle gap columns. The full vector is encoded by its compressed vector and the nonnegative middle entries whose sum equals gap number six. When that sum is positive, its entries divided by their sum are the mixing coefficients for the different middle placements. The zero-sum case is checked separately.
* **Finite bounds.** `all_finite` covers all **9,564** lifted vertices for dimensions 4 through 15, including strict inequality at every losing ray and placement. The independent Python check covers all **34,104** lifted vertices through dimension 27.
* **Infinite bounds.** `all_signs` recomputes the 448 Newton coefficient sign tests from the ray statistics. `interpolation` proves the cubic Newton identity symbolically. `infinite_strict` gives strict inequality for every noncentral ray on both unbounded progressions. `central_optimum` proves the integer block-size optimizer and uniqueness. `every_vertex` combines both ranges.
* **Spectrum-level statement.** `spectrum_bound` gives the nonnegative cross-multiplied purity deficit and characterizes equality for the explicit list of lifted spectral entries at every integer dimension. `lift_trace` and `lift_energy` prove the formulas for their sums and sums of squares. Row 177 is the single spike. Row 87 is central, with block size ⌈(3n)/2⌉. Table indices are zero-based.

* **Normalization and convex combinations.** `normalized_purity` proves the rational purity inequality after establishing positive trace and denominator. `polytope_bound` proves the upper bound and unique equality state on the real convex hull of normalized generators. Its proof verifies the sum-of-squares convexity inequality. `polytope_attained` proves that the winning spectrum belongs to that polytope and has exactly the specified purity.

The Lean statements cover the spectral cone, its gap lifts, and the normalized vertex polytope. The physical interpretation uses Hildebrand's APPT characterization and Tran's ASEP inclusion. The identification of the trace-one slice with the convex hull of normalized generators is the usual normalization of finite conic combinations. Those interfaces are analytical; the project does not define density matrices, partial transpose, or absolute separability in Lean.

## Theorem 2

The five-dimensional verifier uses the cuts with 2, 3, and 5 leading ones. Signed minors and double description agree on all 750 compressed rays. The finite check covers $25\le n\le40$.

At $n=25$ the extra tied vertex has weights $(9,4^{[39]},3^{[85]})$. Its unnormalized Hildebrand matrix has diagonal 6, exceptional off-diagonal entry $-6$ on pair $(1,2)$, and entry $-1$ on the other pairs. The integer vector $(6,6,1,0,0)$ gives quadratic form $-18$.

The data include 749 strict certificates for all $n=26+j$, $j\ge0$. Write $g$ for the middle gap, $\ell$ for the low level, $R=2\ell+g$, and $T,E$ for the trace and squared norm with every extra entry low. If $g=0$, check $5T^2-24nE>0$. Otherwise check $20(RT-E)-24nR^2>0$. Moving a middle placement preserves $K=RT-E$, and $R^2T^2-4KE=(RT-2K)^2$. The Newton expansions have positive constants and nonnegative higher differences. The central ray gives deficit $5(h-2n)^2$, proving uniqueness. This argument covers the unbounded range independently of the published threshold.

## Theorem 3

The Bernstein verifier is standalone. After scaling by $2t$, the weights are quadratics in $u=t-1$ with ascending coefficient triples

* $A=(m+1,3m+3,6)$
* $B=(m+1,m+3,2)$
* $C=(m-1,m+1,2)$.

For the purity benchmark $a/b$ write $D=aT^2-bE=\sum_{i=0}^4q_i(h)u^i$. In the finite range the verifier substitutes $u=v/(1-v)$, clears denominators, and checks nonnegative Bernstein coefficients after exact midpoint subdivision. There are 195,810 admissible triples for $4\le m\le9$. The maximum subdivision depth is two.

On the twelve progressions $n=2m^2-4+e+2j$, $e\in\{0,1\}$ and $j\ge0$, use the central purity as the benchmark. This suffices because the conjectured value is the maximum of the two branch values.

1. At $h_0=\lceil(m-1)n/2\rceil$, $q_0(h_0)=0$. In $y=h-h_0$, the expression is $a_0y^2+b_0y$ with $a_0\ge|b_0|$. Its sign follows from integer $y$, including the odd-parity rounding.
2. For $i=1,2$, write $q_i(h)=a_i h^2+b_i h+c_i$. Verify $a_i>0$ and $4a_ic_i-b_i^2\ge0$.
3. For $i=3,4$, the quadratic coefficient vanishes identically. Both endpoint values at $h=0,mn$ are nonnegative.

At fixed parity each sign polynomial has degree at most six in $j$. The benchmark numerator is at most linear, the denominator at most quadratic, and evaluating a coefficient at affine $h$ has degree at most three. The script checks the exact Newton coefficients and the vanishing identities. Thus all $q_i(h)$ are nonnegative throughout the admissible range. This covers every $t>1$ without invoking an unbounded-dimension APPT purity theorem.

The family of Tran's Proposition 4.3 starts at $m=3$. The same verifier covers the qutrit base case separately, with 176 finite triples and two infinite progressions. At $m=10,n=38,h=160,t=7/2$ it checks Tran's exact simple-head APPT criterion and the positive excess $165316/2864737832445$. Together these checks establish the sharp local-dimension threshold within that family.
