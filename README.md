# Three relays and special relativity

How much can an observer learn from the largest triangle that fits between a signal's departure and its deadline?

**The best pair of fixed sampling times is halfway and either one-quarter or three-quarters of the way through.** Here “best” means the least worst-case amplification of absolute error in a ratio of squared optimal scores when estimating squared speed. The sharp factor is **4**. Two fixed interior times that both miss halfway can give exactly the same readings at rest and in motion.

This is a conditional theorem about a flat, isotropic propagation model. Its motivation is the shared-index price in arithmetic tensor geometry (ATG). The strongest candidate for originality is the sampling theorem. The [prior-art comparison](docs/prior-art.md) explains the overlap with earlier work and the limits of that assessment.

## The measurement

Use one observer's Euclidean spatial coordinates. The two events have elapsed time $\Delta t$, spatial separation $r$, and $T=c\Delta t>r$ for a positive signal speed $c$. At fractional time $s$, each relay must be reachable from the first event and able to reach the second by the deadline. The feasible set is the intersection of balls of radii $sT$ and $(1-s)T$ centered at the two endpoints.

For one shared binary index, score each simultaneous relay triangle by its semiperimeter. Write $W_s$ for the largest feasible score at time $s$. Each maximum used below is attained. The three sites lie in a plane even though the observer has three spatial dimensions.

Measure the two maxima in the same units and form

$$
z=\frac{W_{1/4}^2}{W_{1/2}^2},\qquad B=\frac{r^2}{T^2}.
$$

The exact recovery rule is

$$
B=\begin{cases}
1-\frac{1}{4z} & z\le 1/2,\\
\frac{1}{4(1-z)} & z>1/2.
\end{cases}
$$

For example, $T=10$ and $r=6$ give $z=25/64$, hence $B=9/25$ and an endpoint speed of $0.6c$. A common multiplicative conversion factor cancels. This recovers the magnitude of the endpoint displacement per unit time in the chosen frame. It gives no direction or intermediate trajectory.

## What Lean proves

| Result | Main declaration and source |
| --- | --- |
| The global maximum is $W_*=(3\sqrt 3/4)\sqrt{T^2-r^2}$. A midpoint equilateral triangle attains it. | [`Clock.exact_maximum`](ATGSR/Clock.lean) and [`atg_attained`](ATGSR/ThreeSites.lean) |
| Every moving, timelike planar configuration falls strictly below the three-dimensional bound. | [`TwoDimensions.strict_bound`](ATGSR/TwoDimensions.lean) |
| An exact deficit identity controls timing error and departure from the optimal shape. | [`Stability.decomposition` and `timing`](ATGSR/Stability.lean) |
| The quarter/midpoint decoder works for all maximizers, including a common unknown positive scale. | [`Slices.any_best`](ATGSR/Slices.lean) and [`Observable.shared_scale`](ATGSR/Observable.lean) |
| Both branches of the forward response are attained, and every squared speed in $[0,1)$ is realized. | [`Design.measurement`](ATGSR/Design.lean) and [`Sampling.realized`](ATGSR/Sampling.lean) |
| Omitting the midpoint permits exact collisions. The optimal companion times are $1/4$ and $3/4$. | [`Sampling.ambiguous` and `optimal_times`](ATGSR/Sampling.lean) |
| The inverse error factor is sharp for every companion time. | [`Condition.lower`](ATGSR/Condition.lean) and [`Optimal.inverse_iff` and `minimax`](ATGSR/Optimal.lean) |
| Any map on all of flat spacetime preserving every positive maximum is a linear Lorentz isometry followed by a translation. | [`Observable.peak_rigidity`](ATGSR/Observable.lean) and [`Rigidity.global_rigidity`](ATGSR/Rigidity.lean) |
| Common-density diamond counts give a second route to rigidity. The density assumption matters. | [`Bridge.calibrated_rigidity`](ATGSR/Bridge.lean) and [`Clock.scale_ambiguity`](ATGSR/Clock.lean) |
| With longitudinal coordinates and the stated normalization one obtains the usual Lorentz boost and its kinematic consequences. | [`Boost.standard_boost` and corollaries](ATGSR/Boost.lean) |

[Read the worked proofs](docs/derivation.md) for the mathematical argument and the limits of the physical interpretation.

## Scope

The project takes the binary semiperimeter objective from an external asymptotic wire lower bound. We do not formalize that external theorem or identify wire cost with elapsed time. The Euclidean slices and the spherical propagation constraints are model inputs. The inverse result survives removal of the common ATG coefficient, so it is also a result about ordinary geometry. The proofs establish no new law of physics or experimental prediction.

## Reproduce the checks

Use Git, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan) with the toolchain pinned in `lean-toolchain`. From the repository root run

```sh
lake exe cache get
python3 scripts/verify.py
sha256sum -c verification/SHA256SUMS
```

The verifier builds [the project](ATGSR.lean), checks the mathlib revision, matches the theorem list to [Audit.lean](Audit.lean), inspects the reported axiom dependencies and runs `lake env leanchecker -v ATGSR`. It fails on warnings or errors. The allowed logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. Module replay covers the project's declarations with the pinned dependencies loaded.

The recorded run lists **117 theorem declarations across 18 source modules**. The root import module brings the replay total to 19. See the [verification log](verification/lean.log) and [source checksums](verification/SHA256SUMS). These are counts of formal declarations, including supporting lemmas and examples. Historical priority and physical assumptions lie outside the scope of a Lean check.
