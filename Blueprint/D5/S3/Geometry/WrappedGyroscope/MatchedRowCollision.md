# Independent orientations with a common projection report

## Abstract

Can two routes with independently fitted unit orientations produce identical labeled projection readings?

Let the real inner-product space E have dimension d. One setting reads the inner product with a for the first route and with b for the second, where the two row vectors have equal length. The other m settings use arbitrary row pairs Aᵢ and Bᵢ. The two routes may fit different unit orientations, each held fixed throughout its own settings. The anchor readings are ⟨a,x⟩ and ⟨b,y⟩. Each additional setting reads ⟨Aᵢ,x⟩ and ⟨Bᵢ,y⟩. Below, matching means equality of each pair of corresponding signed readings.

**Theorem 1.1 (A subspace of matching projection readings).**

$$\begin{aligned}&m<d\Rightarrow \exists R, K\quad Ra=b,\quad d\leq\operatorname{dim} K+m\\&\exists u\in K,\quad \operatorname{norm}(u)=1\\&\forall x\in K\quad \operatorname{matching}(x, Rx)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/MatchedRowCollision.aligned_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflect in the orthogonal complement of a−b. Equal length gives Ra=b, including a=b, when the reflection is the identity. Since R is a linear isometry, the first coordinates agree for every x. Each remaining discrepancy is the linear functional x↦⟨Aᵢ,x⟩−⟨Bᵢ,Rx⟩. Their common kernel K has codimension at most m by rank–nullity. The strict dimension budget leaves a nonzero vector in K. Normalizing it produces the two unit orientations u and Ru. Every vector in K gives matching signed reports.

For the four real coordinates of a unit quaternion, one matched row and three additional settings therefore admit a common report. Squaring the matched values and applying the same per-setting instrument preserves this coincidence. The native bilateral gates act by norm-preserving quaternion multiplications on unit route endpoints. Their paired rows thus satisfy the equal-length premise. The source experiment also compares six and seven fixed native addresses for two specified endpoints. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336469736

With five freely selected squared readings in four dimensions, a design can separate every independent pair of unit orientations. Use e₁ for every row of the first system. The second uses e₁,e₂,e₃,e₄ and (3e₁+4e₂)/5. Equalities in the first four squares would give each coordinate of y absolute value c=|x₁|, hence c=1/2 by unit length. The absolute value of the last reading on y is then either 7c/5 or c/5. Both differ from c. All row vectors have unit length. This example uses the freedom to choose each row pair separately.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/MatchedRowCollision.aligned_collision`
