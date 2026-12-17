# What an optimal relay triangle measures

## 1. Start with reachability

A signal has a deadline. Work in one flat chart with Euclidean space of dimension three. A nonnegative additive scalar reach function on nonnegative durations is monotone and agrees with a linear function first on rational durations and then on real durations. [Reach.lean](../ATGSR/Reach.lean) proves this without assuming continuity. Spherical reach and agreement on a positive propagation rate $c$ across charts are additional inputs.

Set $T=c\Delta t$, put the first spatial endpoint at the origin and the second at $r e_1$, and assume $0\le r<T$. Define $Q=T^2-r^2$. A simultaneous relay at fractional time $s$ can occupy $X$ if

$$
\lVert X\rVert^2\le s^2T^2,\qquad
\lVert X-r e_1\rVert^2\le (1-s)^2T^2.
$$

The file [ThreeSites.lean](../ATGSR/ThreeSites.lean) uses centered coordinates $p=X-sr e_1$. The score for side lengths $a,b,d$ is $W=(a+b+d)/2$. This choice uses the planar shared-index coefficient with $\log_2 2=1$. The problem optimizes a geometric score over allowed placements. It does not model the cost or causal schedule of physically copying a bit between the simultaneous sites.

## 2. Why the largest triangle measures the interval

Multiply the two inequalities by $1-s$ and $s$ respectively and add. The longitudinal cross terms cancel, leaving

$$
\lVert p\rVert^2\le s(1-s)Q\le Q/4.
$$

For three such points $p_i$, expansion of the squared distances gives

$$
4W^2\le 3(a^2+b^2+d^2)
=9\sum_i\lVert p_i\rVert^2-3\Big\lVert\sum_i p_i\Big\rVert^2
\le 27Q/4.
$$

At $s=1/2$, take an equilateral triangle in the plane perpendicular to the endpoint displacement, centered at $r e_1/2$ with circumradius $\sqrt Q/2$. Its vertices meet both constraints with equality. Thus

$$
W_*=\frac{3\sqrt 3}{4}\sqrt{Q}.
$$

The two transverse directions matter. In two spatial dimensions with $r\ne0$, equality would force all three centered vertices onto one transverse line with equal positive radii and zero sum. Three signed copies of the same nonzero number cannot sum to zero. [TwoDimensions.strict_bound](../ATGSR/TwoDimensions.lean) proves the strict inequality for each feasible triangle. The exact planar optimum is outside its scope.

The loss from a suboptimal placement also has an exact expression. Write $\delta_i=s(1-s)Q-\lVert p_i\rVert^2$. Then

$$
4(W_*^2-W^2)=27Q(s-1/2)^2+9\sum_i\delta_i+
3\Big\lVert\sum_i p_i\Big\rVert^2+(a-b)^2+(b-d)^2+(d-a)^2.
$$

Every term is nonnegative. For example $W^2\ge(1-\varepsilon)W_*^2$ implies $(s-1/2)^2\le\varepsilon/4$. [Stability.lean](../ATGSR/Stability.lean) proves this separately from the inverse measurement bound below.

## 3. How speed survives normalization

At the midpoint the maximum measures the invariant interval. A second slice has a different dependence on the endpoints. Write $B=r^2/T^2$, choose $0<s<1/2$, and let $A=1-2s$.

To sharpen the bound at this fixed time, put the center at $kr e_1$. A weighted sum of the two squared reachability constraints for any $0\le k\le1$ gives

$$
\lVert X-kr e_1\rVert^2\le U(k)=(1-k)s^2T^2+k(1-s)^2T^2-k(1-k)r^2.
$$

A transverse equilateral triangle of squared radius $U(k)$ realizes the bound $4W_s^2=27U(k)$ whenever its equator fits. There are two cases.

* For $B\le A$, choose $k=0$. The smaller ball's equator still fits because $r^2+s^2T^2\le(1-s)^2T^2$. Its squared radius is $s^2T^2$, independent of $r$.
* For $B>A$, choose $k=(r^2-AT^2)/(2r^2)$. The two boundaries meet at the transverse circle and $U=Q(r^2-A^2T^2)/(4r^2)$.

Normalize by the squared midpoint optimum. The measured ratio is

$$
f_A(B)=\frac{W_s^2}{W_{1/2}^2}=
\begin{cases}
(1-A)^2/(1-B)& B\le A,\\
1-A^2/B & B>A.
\end{cases}
$$

[Design.measurement](../ATGSR/Design.lean) constructs the optimizers. [Reflection.lean](../ATGSR/Reflection.lean) exchanges $s$ and $1-s$, giving $A=|1-2s|$ for either half. [Sampling.realized](../ATGSR/Sampling.lean) takes $T=1$ and $r=\sqrt B$ to cover the entire physical input range $0\le B<1$.

For $s=1/4$, the transition occurs at $B=z=1/2$. Solving the two branches gives $B=1-1/(4z)$ below the transition and $B=1/(4(1-z))$ above it. The example $T=10,r=6$ has $Q=64$, $z=25/64$ and $B=9/25$. See [Clock.example_two_slices](../ATGSR/Clock.lean).

## 4. Which two times should we observe?

**Necessity of the midpoint.** Suppose two fixed interior times $s,t$ both miss the midpoint. Then $B_0=\min(|1-2s|,|1-2t|)>0$. At $T=1$, the first branch gives exactly the same unnormalized maxima at both times for $r=0$ and $r=\sqrt{B_0}$. A perfect instrument cannot distinguish those two cases. This is [Sampling.ambiguous](../ATGSR/Sampling.lean).

**Sharp conditioning with the midpoint.** Take $0\le x<y<1$ as two possible squared speeds. On a single branch the slope of the secant of $f_A$ is

$$
\frac{f_A(y)-f_A(x)}{y-x}=
\begin{cases}
(1-A)^2/((1-x)(1-y)) & y\le A,\\
A^2/(xy)& A\le x.
\end{cases}
$$

The two expressions for $f_A$ agree at $A$. A secant crossing the transition is a weighted average of one slope from each side. Thus the uniform lower slope is at least $m(A)=\min((1-A)^2,A^2)$. The pairs $(0,d)$ and $(1-2d,1-d)$ as $d$ decreases to zero force both upper bounds on any proposed uniform lower slope. The Lean proof constructs a finite violating pair for any larger proposal. It never evaluates a physical measurement at $B=1$.

Equivalently the smallest possible $K$ in

$$
|y-x|\le K|f_A(y)-f_A(x)|
$$

is $K=1/m(A)$. This is minimized exactly at $A=1/2$, giving $K=4$. Reflection gives $s=1/4$ or $3/4$. See [Condition.lower](../ATGSR/Condition.lean), [Optimal.inverse_iff](../ATGSR/Optimal.lean) and [Sampling.optimal_times](../ATGSR/Sampling.lean).

The error here is an absolute change in the **ratio of squared maxima** between two admissible observations. The output error is in **squared endpoint speed** in units of $c^2$. The result assumes fixed sampling times and a common scale. Independent errors on raw scores or uncertainty in synchronization require a separate analysis. The theorem does not optimize over other encodings or adaptive procedures.

## 5. Two routes to Lorentz rigidity

**Using the triangle directly.** Define a positive peak as an attainable positive semiperimeter that bounds every feasible score for the same endpoints. [Observable.peak_iff](../ATGSR/Observable.lean) proves that the peak relation is exactly $w>0$ and $w^2=27Q/16$. Positive peaks exist precisely for timelike separations. A global map $F$ preserving every positive peak in the forward direction therefore preserves every timelike squared interval.

[Rigidity.lean](../ATGSR/Rigidity.lean) uses five affinely independent reference events whose pairwise separations are timelike. Their differences give a basis. Polarization reconstructs the basis Gram matrix. Distances to the reference events then determine a point by its inner products against that basis. For an arbitrary pair one can translate the reference configuration far enough in time to make all required comparisons timelike. This extends interval preservation to all pairs and gives

$$
F(p)=F(0)+Lp,\qquad L^\mathsf{T}\operatorname{diag}(1,-1,-1,-1)L=\operatorname{diag}(1,-1,-1,-1).
$$

The conclusion allows time reversal. It concerns a map defined on all of flat spacetime. No continuity or bijectivity of the input map is assumed.

**Using calibrated records.** Put $a=(t+x)/(T+r)$ and $b=(t-x)/(T-r)$ with time in length units. The projected domain is the unit square, the absolute Jacobian is $Q/2$, and the transverse disk has squared radius $Q\min(ab,(1-a)(1-b))$. The model's volume is the iterated disk-area integral

$$
V=\frac{\pi Q^2}{2}\int_0^1\int_0^1\min(ab,(1-a)(1-b))\,db\,da
=\frac{\pi Q^2}{24}.
$$

[NullDomain.lean](../ATGSR/NullDomain.lean) checks the projected domain and inverse coordinates. [Volume.lean](../ATGSR/Volume.lean) checks the radius inequalities and determinant, defines $V$ by this integral and evaluates it. Equality to a separately constructed four-dimensional Lebesgue measure is outside the formalization.

At common density $\rho>0$, the model's record count is $I=\rho V=\rho\pi(16/27)^2W_*^4/24$. [Bridge.calibrated_rigidity](../ATGSR/Bridge.lean) additionally assumes timelike pairs map to timelike pairs and that their counts agree. Doubling the duration at rest and dividing the density by 16 preserves the count while changing the peak. [Clock.scale_ambiguity](../ATGSR/Clock.lean) checks this counterexample.

## 6. From a longitudinal map to the usual boost

[Boost.lean](../ATGSR/Boost.lean) treats a linear longitudinal map with labeled null directions, a positive null scale, a normalized unit time interval and a specified moving origin. In units $c=1$, the null coordinates $t+x$ and $t-x$ scale by reciprocal factors. Sending the line $x=vt$ to the new spatial origin fixes the factors and gives

$$
t'=\gamma(t-vx),\qquad x'=\gamma(x-vt),\qquad
\gamma=\frac{1}{\sqrt{1-v^2}}.
$$

The corollaries include time dilation and longitudinal length contraction. They also give relativity of simultaneity and the velocity transformation $u'=(u-v)/(1-vu)$, which fixes both signal directions. This last calculation specifies a standard axis convention separately from the general isometry theorem. Identifying the model signal with light is a physical assumption.
