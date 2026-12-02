/- GID: D5/S3/LinearAlgebra/Matrix/TransportThreeHeights
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/TransportThreeHeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairwise hidden squared transports can distinguish every mounting at three heights. -/
import D5.S3.LinearAlgebra.Matrix.TransportTableSigns

namespace D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
open _root_.Matrix
open D5.S3.LinearAlgebra.Matrix.TransportTableSigns

/-- The three residual tables obtained using the same input and output mounting. -/
def tripleResidual (direct broken : Fin 3 → Rotation) (f g : Rotation) (n : Fin 3) : Table :=
  squaredTable (mounted f g (broken n) : Table) - squaredTable (mounted f g (direct n) : Table)

private theorem repeated_tangent_column (f : Rotation) (idx : Fin 3 → Fin 3)
    (tangent : ∀ n, column f (idx n) 0=0) : ∃ i j, i≠j ∧ idx i=idx j := by
  by_contra! distinct
  have inject : Function.Injective idx := by
    intro i j eq
    by_contra ne
    exact distinct i j ne eq
  have surj := Finite.injective_iff_surjective.mp inject
  have row (i : Fin 3) : (f:Table) 0 i=0 := by
    obtain ⟨n,rfl⟩ := surj i
    simpa only [←column_apply] using tangent n
  have orth := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp f.property).1
  have diag := congrArg (fun A : Table => A 0 0) orth
  simp [Matrix.mul_apply,row] at diag

/-- Three nondegenerate heights cannot all be hidden when each relative midpoint is
transverse to orthogonality on tangent directions and preserves no tangent line. -/
theorem three_height_obstruction (direct broken midpoint half : Fin 3 → Rotation) (c z : Fin 3 → ℝ)
    (twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (factorB : ∀ n, broken n=midpoint n*half n)
    (block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (transverse : ∀ i j, i≠j → ∀ w : Fin 3 → ℝ, w 0=0 → w ⬝ᵥ w=1 →
      w ⬝ᵥ ((↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w)≠0)
    (movesLine : ∀ i j, i≠j → ∀ w : Fin 3 → ℝ, w 0=0 → w ⬝ᵥ w=1 →
      (↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w≠w ∧
      (↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w≠-w) :
    ¬∃ f g : Rotation, tripleResidual direct broken f g=0 := by
  rintro ⟨f,g,zero⟩
  have facts (n : Fin 3) := block_facts (twist n) (factorD n) (factorB n) (block n)
  have axes (n : Fin 3) : ∃ i j : Fin 3, column f i 0=0 ∧
      axisHalf (column g j)=axisHalf ((midpoint n:Table) *ᵥ column f i) := by
    have sq (i j : Fin 3) : ((mounted f g (broken n):Table) i j)^2 =
        ((mounted f g (direct n):Table) i j)^2 :=
      sub_eq_zero.mp (congrFun (congrFun (congrFun zero n) i) j)
    obtain ⟨j,i,h⟩ := (half_factors (mounted f g (direct n)).property (mounted f g (broken n)).property
      (raw_twist (mounted_twist (twist n) f g))).mp sq
    exact ⟨i,j,(incidence (block n) (facts n).1 (facts n).2 (factorD n) (factorB n) i j).mp h⟩
  choose idx out tangent axis using axes
  obtain ⟨i,j,ne,rep⟩ := repeated_tangent_column f idx tangent
  let w := column f (idx j)
  let R := (midpoint i)⁻¹*midpoint j
  have t : w 0=0 := tangent j
  have u : w ⬝ᵥ w=1 := by simp [w,column_gram]
  have nonzero := transverse i j ne w t u
  have ai := axis i
  rw [rep] at ai
  have aj := axis j
  by_cases h : out i=out j
  · rw [h] at ai
    obtain ⟨k,eq⟩ := in_line (F:=(↑((midpoint i)⁻¹):Table)) (aj.symm.trans ai)
    have mapw : (R:Table) *ᵥ w=k • w := by
      have inv : (↑((midpoint i)⁻¹):Table) *ᵥ ((midpoint i:Table) *ᵥ w)=w := by
        simpa only [inv_inv] using push_inverse ((midpoint i)⁻¹) w
      change ((↑((midpoint i)⁻¹):Table)*(midpoint j:Table)) *ᵥ w=k • w
      rw [←mulVec_mulVec]
      change (↑((midpoint i)⁻¹):Table) *ᵥ ((midpoint j:Table) *ᵥ w) = k • ((↑((midpoint i)⁻¹):Table) *ᵥ ((midpoint i:Table) *ᵥ w)) at eq
      simpa only [inv] using eq
    have norm := norm_preserved R w w
    rw [mapw,smul_dotProduct,dotProduct_smul,u] at norm
    have unitSign : k=1 ∨ k= -1 := by
      simp at norm
      exact mul_self_eq_one_iff.mp norm
    rcases unitSign with hk|hk
    · exact (movesLine i j ne w t u).1 (by rw [mapw,hk,one_smul])
    · exact (movesLine i j ne w t u).2 (by rw [mapw,hk,neg_one_smul])
  · have zeroDot : w ⬝ᵥ ((R:Table) *ᵥ w)=0 :=
      (relative_dot _ _ _ _).trans (perpendicular_line h ai.symm aj.symm)
    exact nonzero zeroDot

end D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
