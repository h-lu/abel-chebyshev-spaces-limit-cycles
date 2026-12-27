# Guide to the four Abel equation proofs

The entry point is [Solution.lean](Solution.lean). All four theorems are in the namespace `AbelChebyshev`. The [common definitions](Abel/Definitions.lean) come from the frozen statement. In particular a closed orbit is a single solution on the entire interval with equal endpoint values. All orders and leading signs refer to the return displacement in the original initial value.

## Correspondence with the paper

| Paper | Lean proof route |
| --- | --- |
| Proposition 2.1 and §2 | The full-interval Volterra operator gives analytic dependence. The exact secant equation gives uniqueness and the multiplier. A closed bounded tube argument handles continuation. |
| Theorem A and §3 | A small scale in the time profile accommodates the entire input list. Repeated division and positive moments give the zero count needed from the interpolation lemma. Reciprocal comparisons confine all closed trajectories. |
| Theorem B and §4 | A free family at a common profile, two escape coordinates and successive insertions on the right half preserve the earlier contacts for both signs. |
| Theorem C and §§5–6 | Raising order at infinity and inserting a prescribed contact are separate steps. Controls on increasing complex compact sets give the half-open interval of analyticity. |
| Corollary 3.3 | Triple polynomial primitives and weighted Rolle give the larger family directly. |

This guide identifies the arguments for the four statements. Auxiliary formulas from the paper that these proofs replace, such as the explicit interpolation remainder, have no role as hypotheses.

## Return map and coefficient spaces

[Path](Abel/Path.lean), [Volterra](Abel/Volterra.lean) and [Flow](Abel/Flow.lean) work on continuous paths on the fixed interval. The residual equation for an initial value \(r\) is
\[
 x(t)-r-\int_0^t (A(s)x(s)^3+B(s)x(s)^2)\,ds=0.
\]
An integrating factor gives a two-sided inverse for the linearized Volterra operator. The analytic implicit function theorem gives a local analytic solution map at each full trajectory, also allowing both coefficient paths to vary. The secant equation for two actual trajectories gives uniqueness on the closed interval, order preservation and the positive derivative of the terminal value. Bounded tubes are closed under limits of initial data. Together with order preservation this gives the interval property in [`returnFacts`](Abel/Return.lean#L113) for continuous coefficients and every \(T>0\).

[Orders](Abel/Orders.lean) proves the center or isolated fixed point alternative and identifies the derivative test with analytic order and the first nonzero Taylor coefficient under `ReturnFacts`. The [reduction identity](Abel/Reduced.lean#L66) on the actual return domain is
\[
 P(r)-r=rP(r)\int_0^T(B(t)+A(t)x(t,r))\,dt.
\]
Its proof also applies at zero. Since \(P'(0)=1\), the two factors outside the integral add exactly two to the order there. Away from zero they preserve the order. The padding of the terminal function outside the domain plays no role.

[Rolle](Abel/Rolle.lean) counts finite selections of zeros with weights, including endpoint derivatives. [Basis](Abel/Basis.lean) and [Four](Abel/Four.lean) handle linear independence of the restricted functions and each nonempty prefix. For the ordered family \(1,t,t^2,f\) the nonvanishing third derivative supplies the required bounds. The constant first generator is positive. This is the extended complete Chebyshev condition used in every construction.

The [supplement on endpoints](ReturnEndpoints.lean) derives the physical multiplier formula, divergence of the maximum absolute value of a trajectory as the initial value tends to any finite boundary point from inside the domain, and finiteness of the closed initial values on compact subsets in the noncenter case. Its [sequence theorem](ReturnEndpoints.lean#L115) combines the two endpoint assertions for a convergent sequence of pairwise distinct closed initial values when the origin has finite order. This separately checked module imports only [Reduced](Abel/Reduced.lean).

## Theorem A

[`theoremA`](Solution.lean#L20) treats the list in its given order, with both signs allowed. The node at zero has reduced weight \(m_0-2\), which may vanish. If \(N=m_0-2+\sum_i m_i=0\), [Empty](Abel/Empty.lean) uses \(A=0\), \(B=1\) and the cubic generator.

For \(N>0\), let \(n=N-1\). The scale in [Base](Abel/Finite/Base.lean) puts every prescribed point strictly inside the unperturbed domain. The normalized first variation is a rational integral in the initial value. Dividing successively at the specified zeros produces orthogonality against powers for a strictly positive weight. [Orthogonal](Abel/Finite/Orthogonal.lean) and [Interpolate](Abel/Finite/Interpolate.lean) prove nonsingularity, exclude further model zeros and control the two endpoint values of the monic degree-\(n\) polynomial. [Perturb](Abel/Finite/Perturb.lean) and [Stability](Abel/Finite/Stability.lean) impose the required jets on the actual equation and exclude additional zeros on compact subsets.

The compactness step is essential for the global count. [Separation](Abel/Boundary/Separation.lean) and [`compact_guard`](Abel/Finite/Halves.lean#L170) compare reciprocal trajectories on the two halves for each sign. Every closed initial value lies in one compact subset of the original domain when the positive perturbation is small enough. [`Grid.realize`](Abel/Finite/Realization.lean#L71) combines this with the order calculation, the polynomial degree bound \(\max(3,2N-2)\), the [shape estimates](Abel/Finite/Shape.lean) and [geometry](Abel/Geometry.lean). The same choice has affine \(B\), both simple coefficient zeros at distinct points, a unique simple interior Wronskian zero on the closed interval, and both span sign-change properties. The argument includes \(k=0\) with \(m_0>2\).

## Theorem B

[`theoremB`](Solution.lean#L75) uses a single pair of profiles for both signs and all indices. [Continuation](Abel/Continuation.lean) and [Segment](Abel/Segment.lean) justify full outward solutions, time changes and the join. The [invariant](Abel/Infinite/Invariant.lean) gives a regular coordinate at each infinite input. A local deformation through a quadratic patch and the moment calculation in [Initial](Abel/Initial/Free.lean) give a family whose finite observations can be prescribed independently.

[Raise](Abel/Infinite/Raise.lean) and [Contact](Abel/Infinite/Contact.lean) preserve earlier observations while adding escape derivatives and new contacts. [`Station.prescribe`](Abel/Infinite/Prescribe.lean#L48) passes to a smooth limit using summable derivative bounds. [`Bounded.realize`](Abel/Bounded/Pair.lean#L33) retains the origin order, including the case \(M=2\) via the relative scale of the two halves. [Coefficients](Abel/Bounded/Coefficients.lean) verifies smoothness and the third derivative condition through the join. [Domain](Abel/Bounded/Domain.lean#L71) proves both inclusions for the open bounded domain. [Cycles](Abel/Bounded/Cycles.lean#L86) transfers jets and corrects the orientation by \((-\theta)^k\) to obtain the requested leading signs. The two sequences converge to opposite endpoints. The statement allows intervening cycles.

## Theorem C

[`theoremC`](Solution.lean#L114) combines [`Global.Growth.realize`](Abel/Limit/Realization.lean#L28) with the unconditional proof [`Raise.growth`](Abel/Raise/Growth.lean#L43). The latter increases the order at the positive end while keeping the previous contacts and excluding new positive zeros in this step.

1. [Physical](Abel/Inward/Physical.lean) uses \(u=2t/T-1\), \(A=(2/T)u\) and \(B=(2/T)b(u)\). Comparing the two inward maps and matching their end ranges allows a join for every real initial value. The difference of the two maps detects closed trajectories. [Intercept](Abel/Intercept/Ends.lean) supplies finite-stage analytic observations through the positive reciprocal endpoint.
2. [`first_stage`](Abel/Global/Seed.lean#L83) starts with no finite positive contact. A shrinking perturbation controls the next order. [Moment](Abel/Raise/Moment.lean), [Model](Abel/Raise/Model.lean), [Short](Abel/Short/Leading.lean), [Inner](Abel/Raise/Inner.lean) and [Outer](Abel/Raise/Outer.lean) compare the scaled response with the true solution at the endpoint, in the intermediate region, and away from the perturbation. [Restore](Abel/Pulse/Restore.lean) and [Trials](Abel/Raise/Trials.lean#L85) recover the observations after analytic regularization.
3. [Insertion](Abel/Unfold/Insert.lean#L65) consumes the required number of orders at the endpoint to put a contact at a new reciprocal node. [`Growth.advance`](Abel/Limit/Sequence.lean#L38) first increases the available order by \(1+k\), then inserts a contact of order \(k\). The new positive reciprocal node can be arbitrarily small, so each lower bound \(L_n\) can be met.
4. [`regular_limit`](Abel/Limit/Chain.lean#L99) uses real derivative bounds on the closed interval and complex uniform bounds on increasing compact sets. It preserves the [geometry](Abel/Inward/Geometry.lean#L97), gives smoothness on \([0,T]\) and analyticity on \([0,T)\), including the initial endpoint.
5. [Exhaustion](Abel/Limit/Exhaustion.lean#L63) retains the exact jets in the limit. Every positive reciprocal input eventually lies above the moving cutoff \(2^{-n}\), so the finite exclusion statements rule out any additional positive zero. Separation on the nonpositive side excludes every negative closed initial value. [`physical`](Abel/Limit/Exhaustion.lean#L77) yields the full real domain, order two at zero and the exhaustive set \(\{0\}\cup\{r_n\}\). [`sequence_signs`](Abel/Inward/Signs.lean#L87) gives \((-1)^{\sum_{j=0}^n k_j}\), including the current index.

## Corollary 3.3

[`corollary33`](Solution.lean#L130) uses Theorem A for the full finite prescription. [`FourSpace.enlarge`](Abel/Enlarge.lean#L100) extends the ordered polynomial family to any fixed \(d\ge4\) by adjoining triple primitives of \(X^j f'''(X)\) for \(j\ge1\). Three weighted Rolle steps and cancellation of the nonzero factor \(f'''\) reduce the new prefix tests to powers. Independence gives dimension exactly \(d\) on the restricted functions. The list \(1,\ldots,K+1\) with all multiplicities one gives the second assertion. **The dimension stays fixed. The polynomial space and degrees can depend on the prescription or on \(K\).**
