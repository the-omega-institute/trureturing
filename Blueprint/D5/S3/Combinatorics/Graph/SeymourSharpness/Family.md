# Exact Seymour-distance sharpness for every parameter

## Abstract

Exact Seymour-distance sharpness for every parameter

Theorem 1.2 of the cited paper gives the sharpness construction developed in its Section 3. The stated theorem gives the lower distance bound; its block V_r supplies exact attainment. The reusable SeymourSharpness library supplies the dependent composition, modular circulants, block construction and neighborhood calculations. The two sharpness conclusions combine its minimum-root characterization and walk lower bound with a rooted bound for balanced compositions over successor windows, then reindex the actual relation to Fin n. The finite sharpness construction is from the cited paper. The successor-window estimate below concerns a structured class and does not prove the proposed universal upper bound for arbitrary oriented graphs.

The theorem D5.S3.Combinatorics.Graph.SeymourSharpness.Mstep.mstep_minimum_root_bound allows independent universes for an arbitrary index type I and its dependent carriers C_i, each finite and nonempty, and every natural m>=1. At every index i the successor sigma has no return sigma^t(i)=i for 1<=t<=2m. This condition permits cycles longer than 2m and does not require injectivity or surjectivity. Each internal relation A_i is asymmetric and pointwise balanced: its outdegree equals its exact second degree. On the one actual Sigma composition, edges go to every vertex of each of the first m successor fibers, or to an internal neighbor with equality transport. Exact second neighbors exclude the root and its direct neighbors and require two actual edges. Every globally minimum-outdegree root (i,a), with actual degree delta and internal degree d_0, has an actual walk to a Seymour endpoint of natural length k <= ((delta-(m-1))/3)-d_0. Division is floor division, both subtractions truncate at zero, and zero walks are retained. Neither I nor the total carrier must be finite; unequal fiber sizes are allowed. There is no kernel-vector, degree, order, m, or path-length cutoff assumption.

For the estimate, put tau=sigma^m and let S_j be the sum of fiber sizes at sigma^s(tau^j(i)) for 1<=s<=m. No return at every index through 2m separates all positions in the first two windows, even for noninjective sigma. The actual first and exact second degrees at a vertex above tau^j(i) are its internal degree plus S_j and S_(j+1), respectively. The existing finite-orbit walk lift for tau, mapped into the actual first-m graph without changing length, realizes every j-step comparison. Failure at all reachable endpoints through T gives S_(j+1)<S_j for j<=T. Induction then gives S_j+j<=S_0 for j<=T+1. The comparison fiber tau^(T+1)(i) is the last fiber of S_T. The other m-1 fibers are nonempty, and the disjoint internal first and exact second neighborhoods exclude their root; hence 2e+m<=S_T for an internal degree e there. Global minimality gives delta<=e+S_(T+1), while delta=d_0+S_0. Together these yield the successor-window barrier 3(T+d_0)+m+2<=delta. Substituting T=((delta-(m-1))/3)-d_0 contradicts natural arithmetic, including both truncation cases. This is an internal structural result. The unrestricted every-minimum-root radius conjecture of Sadhukhan and Sen remains unresolved; global Seymour existence and finite cycle-power kernel results do not supply that radius.

**Theorem 1.1 (Every minimum root has exact distance r).**

Lean statement: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arpan Sadhukhan; Sagnik Sen (2026). *Locating a Seymour vertex in oriented graphs having minimum outdegree at most 7*. URL: <https://arxiv.org/abs/2606.30588v2>.

*Commentary.*

Exactly the q vertices of block zero have minimum outdegree delta=3r+2. For 1<=i<=r, the degree is the integer part of (delta-i)/2 plus delta-i, which exceeds delta. The final two blocks have degrees r+2delta+1 and delta+q. Blocks before r have exact second degree one less than first degree, while block r is Seymour. Each arc stays in its block or advances one block, so projection bounds all walks to Seymour endpoints below by r. To apply mstep_minimum_root_bound uniformly at m=1, take I=ZMod(r+3), C_i=ZMod(blockSize(q,r,i)), sigma(i)=i+1, and A_i=internal(q,r,i). The cycle is asymmetric, each fiber is nonempty for q positive, and internal_degrees supplies pointwise balance at every vertex. The characterization minimum_iff gives global minimality of each root under consideration, and its internal degree is zero. The no-return condition through 2m=2 follows from cycle asymmetry. At m=1 the corrected radius is delta/3 minus the internal degree. The D5 successor-window estimate therefore gives a walk to a Seymour endpoint of length at most (3r+2)/3=r. The existing lower bound forces that very walk to have length exactly r. All statements include r=0.

**Theorem 1.2 (The finite-carrier existence theorem).**

Lean statement: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arpan Sadhukhan; Sagnik Sen (2026). *Locating a Seymour vertex in oriented graphs having minimum outdegree at most 7*. URL: <https://arxiv.org/abs/2606.30588v2>.

*Commentary.*

For every positive q and every natural r, there exist n and one asymmetric relation on Fin n whose minimum outdegree is 3r+2, which has exactly q minimum roots, and in which every minimum root has a length-r walk to a Seymour endpoint and every walk to every Seymour endpoint has length at least r. The finite reindexing transports the relation, both neighborhood cardinalities, and directed walks. The selected positive-r statement follows directly. The proof also covers r=0 without an additional hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness`
- Truth anchor: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness`
- Dependency: [D5/S3/Combinatorics/Graph/SeymourSharpness/Mstep](Mstep.md)
