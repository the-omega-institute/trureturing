# A common axis for the transported octant probes

## Abstract

Correlated native trigrams give the transported probes opposite click slopes on every common unit axis. The bound below applies to word laws whose slope on each route is constant over unit axes.

**Theorem 1.1 (Sharp opposite click slopes for one finite word law shared by both routes and phase moments, with each route’s slope constant over all unit axes).**

$$p_{D}=\frac{5}{9}+\frac{2\mu}{9},\quad p_{B}=\frac{5}{9}-\frac{2\mu}{9},\quad d_{D}d_{B}<0\Rightarrow \min(|d_{D}|,|d_{B}|)\le \frac{2}{9}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzComountedClick.sharp_common_axis_click` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with a·i+b·j, where a²+b²=1. A quarter turn about −j sends i to k and fixes j. A quarter turn about k followed by one about i sends i to k and j to −i. Write each transported vector as a pure quaternion and conjugate the input direction by it. Take any finite set of phases with real weights summing to one. Within each phase average the readings for b and −b. The resulting bilinear reading on arbitrary axes is diagonal. With μ the weighted sum of b² and t=2μ−1, its diagonal is (−1,t,−t) on the direct route and (t,−1,−t) on the broken route.

Draw a uniform tetrahedral rotation R and independently draw a diagonal half turn Q about y with probability 2/3 or z with probability 1/3. On a common unit axis v, evaluate the diagonal reading on QRv and Rv. Each rotation on these two axes is a word of exactly two native quaternion conjugations. Convert the signed reading u to the click probability (1+u)/2 and erase the word. The two formulas hold for every real μ as affine identities. At μ=0 both click rates equal 5/9. Probability laws on phases give μ between zero and one.

More generally, choose any finite probability law on pairs of native words, with arbitrary lengths and the same weights at both phase moments. For each route suppose the click frequency at μ=1 minus the frequency at μ=0 is the same on every unit axis. Denote the differences by d_D and d_B. If they have opposite signs, their smaller absolute value is at most 2/9. The prepared pair attains the bound. To see it, sum the differences over the three coordinate axes. For each pair of tetrahedral rotations the first sum minus twice the second is at most two, in either order. Taking expectations preserves these inequalities. A positive slope and a negative slope both larger than 2/9 in magnitude would violate one of them.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzComountedClick.sharp_common_axis_click`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance](HurwitzAxisCovariance.md)
