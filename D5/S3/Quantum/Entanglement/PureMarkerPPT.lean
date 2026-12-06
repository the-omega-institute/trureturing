/- GID: D5/S3/Quantum/Entanglement/PureMarkerPPT
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PureMarkerPPT
   mirror-E: none(waiver:arbitrary-finite-dimension)
   anchors: []
   utility: none
   digest: A path-labelled state with pure conditional clock rays is PPT exactly when its record kernel connects only equal rays, equivalently when it is separable. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity

/-! The owner partial transpose acts on the clock. Its full transpose acts
on the path coordinate. The state is given
in the positive cone, so the characterization also applies after dividing
by its positive trace. Conditional vectors can repeat or be dependent. -/
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
open D5.S3.Resource.CompositeCones
open D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity
namespace D5.S3.Quantum.Entanglement.PureMarkerPPT

variable {p d : ℕ}
abbrev Clock (d : ℕ) := Fin d → ℂ
abbrev Record (p : ℕ) := Matrix (Fin p) (Fin p) ℂ

/-- The clock block at paths i,j is the outer product of their conditional kets. -/
def joint (A : Record p) (v : Fin p → Clock d) : Matrix (Fin p × Fin d) (Fin p × Fin d) ℂ :=
  fun i j => A i.1 j.1 * v i.1 i.2 * star (v j.1 j.2)

/-- Nonzero multiples describe the same projective clock state. -/
def SameRay (v w : Clock d) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ t, v t = c * w t

/-- A nonzero matrix entry may connect only identical clock rays. -/
def Mask (A : Record p) (v : Fin p → Clock d) : Prop :=
  ∀ i j, A i j ≠ 0 → SameRay (v i) (v j)

private def raySetoid (v : Fin p → Clock d) : Setoid (Fin p) where
  r i j := SameRay (v i) (v j)
  iseqv := {
    refl := fun _ => ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩
    symm := by
      rintro i j ⟨c,hc,h⟩
      exact ⟨c⁻¹,inv_ne_zero hc,fun t => by rw [h]; field_simp⟩
    trans := by
      rintro i j k ⟨a,ha,h⟩ ⟨b,hb,g⟩
      exact ⟨a*b,mul_ne_zero ha hb,fun t => by rw [h,g,mul_assoc]⟩ }

private def rep (v : Fin p → Clock d) (i : Fin p) : Fin p :=
  (Quotient.mk (raySetoid v) i).out

private theorem proportional (v : Fin p → Clock d) (i : Fin p) :
    SameRay (v i) (v (rep v i)) := by
  exact (raySetoid v).symm (Quotient.exact (Quotient.out_eq _))

private theorem rep_same (v : Fin p → Clock d) (i j : Fin p) (h : SameRay (v i) (v j)) :
    rep v i = rep v j :=
  congrArg Quotient.out (Quotient.sound (s := raySetoid v) h)

private def coeff (v : Fin p → Clock d) (i : Fin p) : ℂ :=
  (proportional v i).choose

private theorem coeff_spec (v : Fin p → Clock d) (i : Fin p) (t : Fin d) :
    v i t = coeff v i * v (rep v i) t := (proportional v i).choose_spec.2 t

private theorem masked_separable (A : Record p) (v : Fin p → Clock d)
    (hA : A.PosSemidef) (hm : Mask A v) : separableCone (joint A v) := by
  classical
  let D (k : Fin p) : Record p := diagonal (fun i => if rep v i = k then coeff v i else 0)
  refine ⟨p,fun k => D k * A * (D k)ᴴ,fun k => vecMulVec (v k) (star (v k)),
    fun k => ⟨hA.mul_mul_conjTranspose_same _,posSemidef_vecMulVec_self_star _⟩,?_⟩
  ext ⟨i,t⟩ ⟨j,s⟩
  simp only [joint,Matrix.sum_apply,kroneckerMap_apply,vecMulVec_apply,
    Pi.star_apply,D,diagonal_mul,diagonal_conjTranspose,mul_diagonal]
  by_cases h : A i j = 0
  · simp [h]
  · have hr := rep_same v i j (hm i j h)
    rw [Finset.sum_eq_single (rep v i)]
    · rw [coeff_spec v i t,coeff_spec v j s]
      simp [hr]; ring
    · intro k _ hn
      simp [Ne.symm hn]
    · simp

private def probe (v : Fin p → Clock d) (j : Fin p) (x y : Fin d) : Fin p × Fin d → ℂ :=
  fun b => if b.1 = j then
    (if b.2=x then v j y else 0) - (if b.2=y then v j x else 0) else 0

private theorem probe_action (A : Record p) (v : Fin p → Clock d)
    (i j : Fin p) (s x y : Fin d) :
    (partialTranspose (joint A v) *ᵥ probe v j x y) (i,s) =
      A i j * star (v j s) * (v i x*v j y-v i y*v j x) := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,probe,partialTranspose,joint,
    mul_sub,Finset.sum_sub_distrib]
  ring

private theorem probe_zero (A : Record p) (v : Fin p → Clock d)
    (j : Fin p) (x y : Fin d) :
    star (probe v j x y) ⬝ᵥ (partialTranspose (joint A v) *ᵥ probe v j x y) = 0 := by
  classical
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,probe_action]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i=j
  · subst i; simp [mul_comm]
  · simp [probe,h]

private theorem ppt_mask (A : Record p) (v : Fin p → Clock d)
    (hv : ∀ i, v i ≠ 0) (h : (partialTranspose (joint A v)).PosSemidef) : Mask A v := by
  classical
  intro i j hij
  obtain ⟨s,hs⟩ : ∃ s, v j s ≠ 0 := by simpa [funext_iff] using hv j
  have hz (x : Fin d) : v i x * v j s = v i s * v j x := by
    have hh := congrFun ((h.dotProduct_mulVec_zero_iff).mp (probe_zero A v j x s)) (i,s)
    rw [probe_action] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hij (by simpa using hs)))
  refine ⟨v i s / v j s,div_ne_zero ?_ hs,fun x => ?_⟩
  · intro h0
    apply hv i
    funext x
    have eq := hz x
    rw [h0,zero_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_right hs
  · field_simp [hs]; linear_combination hz x

/-- The indicated off-diagonal blocks always assemble to a positive operator. -/
theorem joint_positive (A : Record p) (v : Fin p → Clock d) (hA : A.PosSemidef) :
    (joint A v).PosSemidef := by
  classical
  let D := diagonal (fun z : Fin p × Fin d => v z.1 z.2)
  have eq : joint A v = D * A.submatrix Prod.fst Prod.fst * Dᴴ := by
    ext ⟨i,t⟩ ⟨j,s⟩
    simp only [joint,D,diagonal_conjTranspose,mul_diagonal,diagonal_mul,submatrix_apply,Pi.star_apply]
    ring
  rw [eq]
  exact (hA.submatrix Prod.fst).mul_mul_conjTranspose_same _

/-- For nonzero pure marker kets and positive record kernel, PPT and
separability each characterize the same support mask. -/
theorem pure_marker_ppt_iff (A : Record p) (v : Fin p → Clock d)
    (hA : A.PosSemidef) (hv : ∀ i, v i ≠ 0) :
    (((partialTranspose (joint A v))ᵀ).PosSemidef ↔ Mask A v) ∧
    (separableCone (joint A v) ↔ Mask A v) := by
  have hs := masked_separable A v hA
  have hp := ppt_mask A v hv
  rw [posSemidef_transpose_iff]
  exact ⟨⟨hp,fun hm => separableCone_partialTranspose_posSemidef (hs hm)⟩,
    ⟨fun h => hp (separableCone_partialTranspose_posSemidef h),hs⟩⟩

end D5.S3.Quantum.Entanglement.PureMarkerPPT
