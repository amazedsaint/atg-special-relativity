# Derivation

**Preprint** · [Recovering spacetime curvature from relay triangles in five observer frames](paper/relay-curvature.pdf) · [Source and verification](paper/)

As Bob passes Alice, she sends a message to a relay. The relay has to deliver it to Bob ten seconds later. In Alice’s frame, Bob travels at a constant speed and covers six light-seconds in that time.

Where can the relay be five seconds after they meet?

The message has five seconds to reach the relay and five seconds to get from there to Bob. So the relay must lie inside two balls of radius five light-seconds, one centered where Alice sent the message and the other where Bob receives it.

Cut through the overlap with a plane halfway between the centers. Each center is three light-seconds from the plane. By Pythagoras, the disk where the relay can sit has radius

$$
R=\sqrt{5^2-3^2}=4.
$$

The disk is eight light-seconds across. **Bob’s clock advances by eight seconds between the two events.** Why should a circle drawn in Alice’s space tell us what Bob’s clock reads?

We’ll derive the connection by placing three relays in the region where the two balls overlap. Then we’ll turn the problem around. If Alice can measure the largest perimeter at two times, can she work out Bob’s speed even if she doesn’t know the scale on the instrument?

## 1. Give the triangle a price

Arithmetic tensor geometry (ATG) gives us a reason to measure the perimeter. In the [shared-index wire lower bound](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md), the contribution of an index with $d$ possible values is half the perimeter of the convex hull of its sites, multiplied by $\log_2 d$.

Take a single bit shared at three sites. The sites lie in a plane, and $\log_2 2=1$. For a triangle with side lengths $a,b,\ell$, the contribution reduces to

$$
W=\frac{a+b+\ell}{2}.
$$

We’ll call $W$ the price. We borrow this quantity as a geometric score. The ATG theorem concerns an asymptotic wire lower bound. We make no assumption that the three sites can exchange a bit instantaneously or that a particular circuit attains the bound.

At a fraction $s$ of the elapsed time, let $W_s$ be the largest price of any triangle whose three vertices are feasible at that same time. Write $W_*$ for the largest price over all times.

## 2. Find the ball that contains every feasible relay

Work in Alice’s frame. We assume Euclidean space in three dimensions and a signal that can reach every point within distance $ct$ in time $t$. We use the same positive speed limit $c$ in each frame. [Lean proves](ATGSR/Reach.lean) that nonnegative additive reach grows linearly with time. The spherical shape of the reachable set and the common speed limit are physical inputs.

Measure time in units of length by writing $T=c\Delta t$. Let the starting point be the origin and let the reception point be $r e_1$, where $e_1$ is a unit vector along Bob’s motion and $0\le r<T$.

At time fraction $s$, a relay at $X$ must satisfy both inequalities

$$
\lVert X\rVert^2\le s^2T^2,\qquad
\lVert X-r e_1\rVert^2\le (1-s)^2T^2.
$$

Bob is at $sr e_1$ at this time. How far can the relay be from him? Multiply the first inequality by $1-s$ and the second by $s$. These weights put the center of the resulting square exactly at Bob’s position.

$$
(1-s)\lVert X\rVert^2+s\lVert X-r e_1\rVert^2
=\lVert X-sr e_1\rVert^2+s(1-s)r^2.
$$

The weighted right-hand sides add up to $s(1-s)T^2$. Subtract the $s(1-s)r^2$ term to get

$$
\lVert X-sr e_1\rVert^2
\le s(1-s)(T^2-r^2)
\le \frac{T^2-r^2}{4}.
$$

**Here is where the minus sign enters.** Moving the center to Bob’s position uses up $s(1-s)r^2$ of the squared radius. We can now write $Q=T^2-r^2$ for that difference.

Every feasible triangle fits inside a ball of radius $\sqrt Q/2$ centered on Bob at the chosen time. The last inequality can be tight only at halfway, since $s(1-s)=1/4-(s-1/2)^2$.

## 3. Prove that the equilateral triangle wins

A circle in the midpoint plane gave us a promising triangle. We still have to rule out a larger one tilted out of that plane or placed at a different time.

Write $p_1,p_2,p_3$ for the three relay positions relative to Bob at the chosen time. Expand the squares of the three side lengths. The cross terms combine into one square.

$$
a^2+b^2+\ell^2
=3\sum_{i=1}^3\lVert p_i\rVert^2
-\lVert p_1+p_2+p_3\rVert^2
\le\frac{9Q}{4}.
$$

By Cauchy–Schwarz,

$$
4W^2=(a+b+\ell)^2\le 3(a^2+b^2+\ell^2)\le\frac{27Q}{4}.
$$

Equality in the first bound puts all three vertices on the sphere and their centroid at Bob’s position. Equality in Cauchy–Schwarz requires equal sides. At halfway, the plane perpendicular to Bob’s motion cuts both signal spheres in the same circle. Put three vertices $120^\circ$ apart on it. This realizes every equality at once.

$$
\boxed{W_*=W_{1/2}=\frac{3\sqrt 3}{4}\sqrt{T^2-r^2}}
$$

In Alice’s example, the circle has radius $4$, each side has length $4\sqrt 3$, and the price is $6\sqrt 3$. We’ve proved that no other placement can do better.

The construction explains why the number of spatial dimensions matters. In two spatial dimensions with $r>0$, the transverse direction is a line. Three equal-length nonzero vectors on a line cannot sum to zero. The same upper bound is then strict.

[Lean proof of the bound and construction](ATGSR/ThreeSites.lean) · [Exact maximum](ATGSR/Clock.lean) · [Planar obstruction](ATGSR/TwoDimensions.lean)

## 4. Ask what two observers have to agree on

Suppose Alice and Bob each solve the optimization using their own clocks and their own definition of simultaneity. **Assume they agree on the numerical value of every positive maximum, in common units.** They may choose different relay triangles.

In Bob’s frame the two events occur at the same place, so his value of $r$ is zero. Write $\Delta\tau$ for the elapsed time on his clock. Equating the two maxima cancels the factor $3\sqrt 3/4$ and gives

$$
c\Delta\tau=\sqrt{c^2\Delta t^2-r^2}.
$$

For uniform speed $v=r/\Delta t$ this becomes

$$
\Delta\tau=\Delta t\sqrt{1-v^2/c^2}.
$$

Now we can answer the opening question. Alice’s midpoint circle has diameter $8$ light-seconds. Bob’s clock advances by $\sqrt{10^2-6^2}=8$ seconds. Both observers recover the same interval by optimizing in their own frames.

There is a stronger consequence. If a map $F$ on all of flat spacetime preserves every positive maximum, **it must be a Lorentz transformation followed by a translation**. We don’t have to assume $F$ is linear or even one-to-one.

The difficulty is that so far we have squared intervals only for timelike pairs. What can we say about two events so far apart that a signal cannot pass between them?

Choose five reference events far enough in the past that each can reach both events. We can arrange for the reference events themselves to be pairwise timelike, with four independent displacements from the first. For example, in units with $c=1$, use the origin and the four displacements

$$
(1,0,0,0),\quad(4,1,0,0),\quad(6,0,1,0),\quad(8,0,0,1)
$$

and translate the whole configuration into the past. For the quadratic form $Q(t,\mathbf x)=t^2-\lVert\mathbf x\rVert^2$, the identity

$$
2\langle u,v\rangle_Q=Q(u)+Q(v)-Q(u-v)
$$

turns the known intervals into inner products. The reference events determine the inner products of a basis. Comparisons with those same events then fix the coordinates of each target in that basis. That fixes the interval between the targets, even when they cannot signal to each other.

Repeating the argument for any pair extends interval preservation to all pairs. One fixed basis now suffices to write $F(p)=F(0)+Lp$ with $L$ preserving $Q$. The conclusion still allows time reversal.

[Lean proof from positive maxima](ATGSR/Observable.lean) · [The five-reference-event argument](ATGSR/Rigidity.lean)

## 5. Recover the familiar boost

Set both clocks to zero when Alice and Bob meet and put the spatial origins there. Align the $x$ axis with Bob’s motion. Set $c=1$ for this step. Choose the future direction and keep the two signal directions labeled. In the coordinates $u=t+x$ and $w=t-x$, a longitudinal linear transformation preserving those directions scales each coordinate separately. Preserving $uw=t^2-x^2$ forces reciprocal factors.

$$
u'=ku,\qquad w'=w/k,\qquad k>0.
$$

Bob’s path is $x=vt$. His own coordinate is $x'=0$, which means $u'=w'$. Substitute his path into the two equations.

$$
k(1+v)=\frac{1-v}{k}
\quad\Longrightarrow\quad
k=\sqrt{\frac{1-v}{1+v}}.
$$

Adding and subtracting the transformed coordinates gives the usual boost,

$$
t'=\gamma(t-vx),\qquad x'=\gamma(x-vt),
\qquad \gamma=\frac{1}{\sqrt{1-v^2}}.
$$

[Boost.lean](ATGSR/Boost.lean) derives this form under the stated axis and normalization conventions. It also shows how different observers measure a moving rod and why they can disagree about simultaneity. The same calculation gives the velocity addition law.

## 6. Turn the experiment around

Now hide the spatial separation from Alice. Give her an instrument that reports the maximum price at any fraction of the deadline. Its readings all have the same unknown multiplier. **Can she still recover Bob’s speed?**

Go back to the ten-second experiment. At a quarter of the time, the first ball has radius $2.5$ and the second has radius $7.5$. The equator of the first ball perpendicular to Bob’s motion lies entirely inside the second. Each point on it is just

$$
\sqrt{6^2+2.5^2}=6.5
$$

light-seconds from the destination. An equilateral triangle on this equator is as large as the first ball permits. Its price is proportional to $2.5$, with the same factor as the midpoint price.

If Bob had stayed with Alice, the quarter-time price would have been **exactly the same**. The midpoint price would have changed.

| Bob’s motion | Radius at one-quarter | Radius at halfway | Squared price ratio |
| --- | ---: | ---: | ---: |
| At rest | 2.5 | 5 | $1/4$ |
| Moving at $0.6c$ | 2.5 | 4 | $25/64$ |

In this example the first reading gives Alice a reference scale. The second tells her how much the midpoint circle shrank. To see whether this works at every speed, we need to find out what happens when the first ball’s equator stops fitting.

## 7. Derive the speed from two readings

Write $B=r^2/T^2=(v/c)^2$. Choose an earlier sample $0<s<1/2$ and put $A=1-2s$. We want the ratio

$$
z=\frac{W_s^2}{W_{1/2}^2}.
$$

The unknown instrument multiplier cancels. So does the factor that converts the radius of an equilateral triangle’s circumcircle to its price.

**When the first equator fits**, its points satisfy $r^2+s^2T^2\le(1-s)^2T^2$, or $B\le A$. Its radius is $sT$. Divide its squared radius by the midpoint value $Q/4$ to get $z=(1-A)^2/(1-B)$.

**When the first equator no longer fits**, the best circle moves toward the destination. Let $h$ be its distance along the axis from the starting point and $R$ its radius. It lies on both boundaries, so

$$
h^2+R^2=s^2T^2,\qquad (r-h)^2+R^2=(1-s)^2T^2.
$$

Subtract the equations to find $h=(r^2-AT^2)/(2r)$. Why can’t a tilted triangle beat this circle? Repeat the weighted-square argument from Step 2 with weights $1-h/r$ and $h/r$. It puts every feasible point inside the ball centered at $h e_1$ with squared radius $s^2T^2-h^2$. An equilateral triangle on the common circle reaches the bound. Substitution gives $z=1-A^2/B$.

At $s=1/4$ the branches meet at $B=z=1/2$. Alice can decide which formula to use from her reading alone. Solving for $B$ gives

$$
\boxed{
B=\begin{cases}
1-\dfrac{1}{4z} & z\le 1/2,\\[6pt]
\dfrac{1}{4(1-z)} & z>1/2.
\end{cases}}
$$

For the measured value $z=25/64$, Alice gets $B=1-16/25=9/25$. Taking the square root gives **$v=0.6c$**.

The ratio recovers a speed magnitude in Alice’s frame. If Bob changes direction along the way, the same calculation gives the magnitude of his net displacement divided by the elapsed time. The intermediate path remains unknown.

[Both geometric cases](ATGSR/Design.lean) · [Inverse formula](ATGSR/Slices.lean) · [Worked example in Lean](ATGSR/Clock.lean)

## 8. Why measure at a quarter of the deadline?

Two distinct questions determine the sampling times.

**Can we skip the midpoint?** Reflecting a slice through halfway exchanges the roles of the endpoints, so the threshold on either side is $A_s=|1-2s|$. For every interior time except halfway, that threshold is positive. Below it, the optimal price stays at its rest value.

Pick any two fixed interior times $s,t$ that both miss halfway. Choose a moving endpoint with $0<B\le\min(A_s,A_t)$. Both readings will agree exactly with the readings at rest. Even an instrument with perfect precision cannot tell them apart.

**Once we include the midpoint, how should we choose the other time?** The answer depends on which error we care about. We want the smallest constant $K$ such that a change in the squared price ratio between any two valid observations obeys

$$
|B_2-B_1|\le K\,|z_2-z_1|.
$$

Let $A=|1-2s|$. For $B_1<B_2$ on the low-speed branch, subtracting the two ratio formulas gives

$$
\frac{z_2-z_1}{B_2-B_1}
=\frac{(1-A)^2}{(1-B_1)(1-B_2)}.
$$

The slope gets arbitrarily close to $(1-A)^2$ near rest. On the high-speed branch the slope is $A^2/(B_1B_2)$, which approaches $A^2$ as both speeds approach $c$. For a pair that crosses the threshold, split the interval at $B=A$. Its slope is a weighted average of the two resulting slopes. The smaller limiting slope therefore sets the worst case.

$$
K=\frac{1}{\min\{(1-A)^2,A^2\}}.
$$

Moving the sample closer to halfway helps at low speeds and hurts at high speeds. The best compromise makes the two limits equal. This gives $A=1/2$ and **$K=4$**, attained only at $s=1/4$ or $s=3/4$.

For instance, two admissible squared ratios that differ by $0.01$ can differ in squared speed fraction by at most $0.04$ with this design. A different error model, such as independent noise on each raw reading, would need its own optimization.

[Why the midpoint is necessary](ATGSR/Sampling.lean) · [Bounds on the slopes](ATGSR/Condition.lean) · [Proof that the constant is sharp](ATGSR/Optimal.lean)

## What comes from ATG?

ATG supplied a question about the price of sharing a bit. The signal constraints turned it into an optimization over triangles. The maximum recovers the spacetime interval up to a constant, and a second observation recovers a frame-dependent speed.

The constant cancels from the speed calculation. We could have measured the two enclosing radii directly and reached the same result. This limits the physical claim we can make. The derivation assumes a propagation geometry and a rule for comparing observers. Deriving those assumptions from information constraints alone remains open.

The particular result we’re investigating for originality is the combination of the midpoint obstruction and the sharp sampling times under the stated error measure. The [prior-art comparison](docs/prior-art.md) covers the earlier enclosing-ball calculation and classical Lorentz rigidity results. The [extended derivation](docs/derivation.md) also explains what happens to nearly optimal triangles and how calibrated counts of records in a causal diamond give another route to the interval.

## Check the proofs

The [recorded verification run](verification/lean.log) covers **117 Lean declarations** across 18 source modules, including supporting lemmas and examples. Lean replayed 19 modules counting the root import. The [axiom audit](Audit.lean) lists the logical dependencies of each theorem.

With Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
sha256sum -c verification/SHA256SUMS
python3 scripts/verify.py
```

The [verification script](scripts/verify.py) checks the pinned Lean and mathlib versions before accepting the build. It verifies coverage of the theorem list and replays the proofs with `leanchecker`. The external ATG wire theorem and the question of historical priority are outside this verification.
