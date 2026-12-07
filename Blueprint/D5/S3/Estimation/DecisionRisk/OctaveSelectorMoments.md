# The feasible region for erased-height clock moments

## Abstract

Let A consist of the almost everywhere strongly measurable selectors t on J=[1/2,1] with 0 ≤ t ≤ 1 almost everywhere for restricted Lebesgue measure. Write Mₙ(t) for the integral of xⁿt(x) over J, and set L(q)=(15680q²+280q−1)/8928. For every pair of real coordinates (q,z), the following equivalence gives the attainable region.

**Theorem 1.1 (A sharp pair of moment coordinates).**

$$(\exists t \in A, (M_{0}(t),M_{2}(t),M_{4}(t)) = (\frac{1}{4},\frac{7}{24}q,\frac{31}{160}z)) \iff \frac{19}{56} \le q \le \frac{37}{56} \land L(q) \le z \le 1-L(1-q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the height-erased clock experiment a controller chooses an outer radius with conditional probability t(x) at scaled height x. The raw limiting height law is x⁻² dx. Weighting by x² and normalizing gives the second-moment-weighted law 2 dx. Under that law, with action d equal to 1 for the outer radius and 0 otherwise, E[d]=2M₀(t) and E[x²d]=2M₂(t) specify the calibrated rules. The loss x⁴d has risk E[x⁴d]=2M₄(t). Optimizing this bounded loss over the calibrated rules gives the two endpoints. The factors 7/24 and 31/160 are the full-panel integrals of x² and x⁴. The experiment reads q and z as the fourth and sixth clock coordinates after the second is matched.

First place the available quarter mass in [1/2,3/4] to minimize M₂. The sign of x²−(3/4)² certifies this minimum. The complementary rule t↦1−t gives the upper q bound.

For a fixed feasible q, set u=√(7q/6−1/192). The interval [u−1/8,u+1/8] stays inside the octave. Its indicator has the required mass and second-degree moment. Its fourth-degree moment is (31/160)L(q). For its two endpoints a and b, the polynomial (x²−a²)(x²−b²) is nonpositive inside the interval and nonnegative outside. The indicator minimizes the integral against this polynomial among all selectors. Matching M₀ and M₂ cancels the lower terms, leaving the asserted sharp fourth-degree bound.

The complement of the lower extremizer for 1−q gives the upper extremizer for q. A convex mixture of the two selectors attains any intermediate z while preserving mass and M₂. At a collapsed slice take the common endpoint directly. For example at q=z=1/2 the constant selector one half has M₂=7/48 and M₄=31/320. A readout that repeats the quadratic channel in place of the quartic channel misses this attainable pair.

For the clock application with leg ratio r, write dᵣ=2r/(1+r²). The model gives q=1/2−dᵣ/4 and z=1/2−3dᵣ/[2(3+dᵣ²)]. At r=14/5 the target (151/442,73303/332246) exceeds the upper quartic bound. At r=3 the target (7/20,13/56) lies between 1121/4960 and 1179/4960. These are applications to the limiting octave. The independent-flip extension uses the same height-dependent decision rule with two decoder rates. The fixed-mass experiment and the decoder follow-up appear in the omega-unification research discussion at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302372356.

**Theorem 1.2 (A selector of prescribed mass).**

$$\forall m \in (0,1), \forall q,z \in \mathbb{R}, (\exists t \in A, N(t) = (m,q,z)) \iff Q_{-}(m) \le q \le Q_{+}(m) \land B(m,q) \le z \le 1-B(1-m,1-q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_variable_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be the admissible selectors and N(t)=(2M₀(t),(24/7)M₂(t),(160/31)M₄(t)). For 0<m<1 set ℓ=m/2. We seek a selector t with M₀(t)=ℓ, M₂(t)=(7/24)q and M₄(t)=(31/160)z. An interval of length ℓ at the left or right end of the octave gives Q₋(m)=((1/2+ℓ)³−1/8)/(7/8) and Q₊(m)=(1−(1−ℓ)³)/(7/8). A selector exists exactly when Q₋(m)≤q≤Q₊(m) and the two quartic bounds in the display hold.

At fixed q the minimizing interval has center √v, where v=7q/(12m)−ℓ²/12. Its normalized quartic moment is B(m,q)=(160/31)ℓ(v²+ℓ²v/2+ℓ⁴/80). The bounds on q place both endpoints in the octave. For endpoints a and b the sign of (x²−a²)(x²−b²) compares this interval against every selector with the same mass and quadratic moment. Applying that bound to the complementary selector gives the upper boundary. Convex mixtures attain the intermediate quartic moments.

Write e for the independent bit-flip probability η. For 0≤η<1/2 and 0<m<1, among ordered rates whose output at encoder mean m is 1/2, the largest decoder slope is Wη(m)=(1/2)/(max(m,1−m)+η/(1−2η)), written Wₑ(m) in the display.

**Theorem 1.3 (Which two-rate decoder can match all three readouts?).**

$$\forall e \in [0,1/2), \forall x,y \in \mathbb{R}, ((\exists t \in A, \exists (p_{0},p_{1}) \in P, D_{e}(t,p_{0},p_{1}) = (1/2,1/2+x,1/2+y)) \iff \exists m \in (0,1), R(m,m+x/W_{e}(m),m+y/W_{e}(m)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.noisy_octave_decoder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A binary channel flips the outgoing bit independently with probability 0≤η<1/2. The ordered rates belong to P={(p₀,p₁): 0≤p₀≤p₁≤1}. On receiving zero or one the decoder selects the outer radius with probability p₀ or p₁, respectively. For input fraction u its response is p₀+(p₁−p₀)(η+(1−2η)u). Swapping both bit labels handles the opposite rate ordering. For this fixed η, the vector Dₑ(t,p₀,p₁) applies that response to each coordinate of N(t). The output action is the selected radius, and its three weighted risks are the quantities being matched.

Fix any real offsets x and y. The three decoded fractions can equal 1/2, 1/2+x, and 1/2+y exactly when some 0<m<1 satisfies the moment bounds on the right of the display. Here R is the moment region of the preceding theorem and we abbreviate Wη(m) by W for this fixed mass. The first target fixes the intercept at 1/2−wm for slope w=(1−2η)(p₁−p₀). The two rate bounds give w≤W. Mixing an encoder of slope w with the constant m, with weight w/W on the original encoder, preserves all three responses at slope W. Conversely the interval construction supplies an encoder, and the rates p₀=1/2−W(m+η/(1−2η)) and p₁=1/2+W(1−m+η/(1−2η)) attain that slope. At mass 0 or 1 all three normalized coordinates equal the mass, so both offsets vanish. The constant selector one half attains that center at interior mass with both rates equal to one half. At η=29/100 the mass m=1/2 and coordinates q=1/2, z=51/100 give x=0 and y=21/5000. A duplicated quadratic readout cannot realize this quartic displacement.

For leg ratio r=10 put d=2r/(1+r²)=20/101. The angular-clock targets have x=−d/4=−5/101 and y=−3d/(2(3+d²))=−3030/31003. At η=29/100 direct rates (0,1) force m=1/2 and violate the lower quartic bound. At m=7/12 the rates (0,100/107) match all three fractions. Substitution into the lower quartic slack gives −182681265455/177885766269792 at the direct rates and 58844341691875/153693302057100288 at the second pair. In the latter case the other three inequalities are strict as well. The application assumes the indicated three angular-clock weights and independent bit flips. The linked preparation gives the normalization and independent exact arithmetic at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302372356.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.noisy_octave_decoder`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_variable_moments`
