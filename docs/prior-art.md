# Prior art and the novelty claim

Literature check on 17 December 2026. This is a scoped comparison of public sources. It cannot establish universal priority.

## The claim worth testing

Given two fixed interior sampling times, observe the largest semiperimeter of three mutually simultaneous relay sites feasible between the same endpoints in flat three-dimensional space with isotropic signal reach.

1. If both times miss the midpoint, even perfect readings cannot identify every squared endpoint speed. There is a pair of distinct speeds at fixed duration with identical scores at both times.
2. Using the midpoint as denominator, the worst-case absolute error amplification from the squared score ratio to squared speed is exactly $1/\min(A^2,(1-A)^2)$, where $A=|1-2s|$ and $s$ is the other time. Its unique minimum up to reflection is 4 at a quarter of the deadline.

I found no exact match for this combination of non-identifiability and sharp sampling design. It follows by short arguments once the piecewise enclosing-ball formula is available. A reader could reasonably regard it as a corollary of that geometry. The result is a candidate mathematical contribution with an accompanying Lean formalization. No claim of first discovery or first formalization is made.

## Closest comparisons

| Prior work | What it supplies or anticipates |
| --- | --- |
| [OpenAI, Arithmetic tensor geometry, December 11 edition (2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) | An asymptotic lower bound for wire with shared planar indices under specified error conditions. Its binary coefficient motivates the semiperimeter. We take that coefficient as an objective. No claim is made about the physical attainability of a communication protocol saturating the bound. |
| [Pfoser, Tryfona and Jensen, Indeterminacy and Spatiotemporal Data (2005), Fig. 9 and Eq. 10](https://www.dieter.pfoser.org/files/pubs/pdfs/pfoser_indet05.pdf#page=18) | Time slices of an object's possible positions under speed constraints give the same two-endpoint lens geometry in the plane. |
| [Bubeck, Lee and Singh, A geometric alternative to Nesterov's accelerated gradient descent (2015), Algorithm 1](https://arxiv.org/pdf/1506.08187#page=6) | The sharp enclosure of two intersecting balls has the same switch at squared center distance equal to the absolute difference of squared radii. Substituting $sT$ and $(1-s)T$ gives the switch $B=A$. This is the closest overlap with the forward calculation. |
| [Barg, Boyvalenkov and Stoyanova, Bounds for the sum of distances of spherical sets of small size, section 2.1, bound (7)](https://arxiv.org/pdf/2105.03511#page=5) | The simplex attains the spherical distance-sum bound. For three vertices this is the equilateral triangle. Our ball inequality uses an elementary centroid identity and a transverse circle that fits the lens. |
| [Rideout and Wallden, Spacelike distance from discrete causal order, section IV](https://arxiv.org/abs/0810.1768) | Related reconstruction of a spatial sphere distance using causal relations. The objects measured and the inverse question differ from this two-time protocol. |
| [Boguñá and Krioukov, Measuring spatial distances in causal sets via causal overlaps (2024), Eq. 42](https://doi.org/10.1103/PhysRevD.110.024008) | Recovers a Lorentz factor and speed using a ratio of causal-chain lengths. Recovering speed from a dimensionless ratio already has precedents. |
| [Gibbons and Solodukhin, The Geometry of Small Causal Diamonds (2007), Eq. 3](https://arxiv.org/pdf/hep-th/0703098#page=2) | The four-dimensional flat diamond volume is $\pi\tau^4/24$ in natural units. Its fourth-power scaling with a score proportional to $\tau$ is a substitution. |
| [Giulini, Axiomatic Thinking in Physics, slide 20, reporting the Benz and Lester rigidity results](https://www.itp.uni-hannover.de/fileadmin/itp/ag/giulini/papers/AxiomaticsPhysicsZuerich2017.pdf#page=20) | Preservation of a single fixed nonzero Minkowski separation can force a Poincaré motion without assuming continuity or bijectivity. Our five-anchor proof starts from all timelike intervals once the optimal score is recovered. Its general rigidity conclusion is classical. |
| [Zeeman, Causality implies the Lorentz group (1964)](https://doi.org/10.1063/1.1704140) and [Knuth and Bahrenyi, A Derivation of Special Relativity from Causal Sets](https://arxiv.org/abs/1005.4172) | Causal reconstructions of Lorentzian geometry predate this model. Their hypotheses differ from preservation of a measured positive maximum. |

## What the comparison rules out

The derivation does not establish a new theory of special relativity. The signal cones already impose strong structure. Optimizing over triangles recovers a quantity proportional to the invariant interval, and the ratio cancels every fixed multiplicative price coefficient. Thus the inverse theorem also applies if one starts directly with radii of the sharp enclosing balls. Nothing in the proof requires arithmetic error tolerance or a new dynamical law.

## Search scope and open checks

The search covered variants of maximal triangle perimeter in a lens, minimal enclosing balls of intersections, spacetime prisms and time geography, causal-diamond cross sections, reconstruction of speed from causal observables, optimal two-time sampling, inverse Lipschitz constants and Minkowski distance-preserving maps. Relevant terminology spans geometry and tracking as well as relativity. A differently parameterized inverse problem could contain the same result. An independent literature review should compare formulas after the substitution $A=|1-2s|$, $B=(r/T)^2$.

The conditioning theorem concerns deterministic perturbations of a ratio between admissible observations. Open questions include the best design under noise on each raw measurement and whether the same sampling time remains optimal under an alternative error metric.
