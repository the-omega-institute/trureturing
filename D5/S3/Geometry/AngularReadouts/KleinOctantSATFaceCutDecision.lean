/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFaceCutDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFaceCutDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Existential witnesses for row-separated matching feasibility need one face message per column subset. Three signed terms nevertheless recognize the diagonal probes at threshold zero. Polynomially many separated linear reads have a quantitative cut limit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceLocalTransfer
import Mathlib.Data.Nat.Choose.Central

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceCutDecision
set_option autoImplicit false

open KleinOctantSATPermanentRowCut KleinOctantSATFaceLocalTransfer TwoSquareTransfer Finset
variable {k m : ℕ}

theorem cover {I J : Type*} [Fintype I] [Fintype J] (L R : I → J → Prop)
    (exactValue : ∀ a b, a=b ↔ ∃ j,L a j ∧ R b j) : Fintype.card I≤Fintype.card J := by
  classical
  choose tag left right using fun i => (exactValue i i).mp rfl
  exact Fintype.card_le_of_injective tag fun a b eq =>
    (exactValue a b).mpr ⟨tag a,left a,eq ▸ right b⟩

theorem existence_budget {J : Type*} [Fintype J] (L : Top k m → J → Prop) (R : Bottom k m → J → Prop)
    (test : ∀ S T : Half k m, 0<(stack (topProbe S) (bottomProbe T)).permanent ↔
      ∃ j,L (topProbe S) j ∧ R (bottomProbe T) j) : (k+m).choose k≤Fintype.card J := by
  rw [←number]
  apply cover (fun S => L (topProbe S)) (fun T => R (bottomProbe T))
  intro S T
  rw [←test,test_matrix]
  by_cases eq : S=T <;> simp [eq]

private noncomputable def code {I : Type*} [Fintype I] (i : I) : ℤ := ((Fintype.equivFin I i).val:ℤ)

noncomputable def signedLeft {I : Type*} [Fintype I] (i : I) : Fin 3 → ℚ :=
  ![1-(code i:ℚ)^2,2*(code i:ℚ),1]
noncomputable def signedRight {I : Type*} [Fintype I] (i : I) : Fin 3 → ℚ :=
  ![1,(code i:ℚ),-(code i:ℚ)^2]

theorem three_sign_terms {I : Type*} [Fintype I] (s t : I) :
    0<(∑ j,signedLeft s j*signedRight t j) ↔ s=t := by
  have eq : (∑ j,signedLeft s j*signedRight t j)=(1:ℚ)-(code s-code t : ℤ)^2 := by
    simp [signedLeft,signedRight,Fin.sum_univ_three]; ring
  rw [eq]
  constructor
  · intro pos
    have p : (code s-code t)^2 < 1 := by exact_mod_cast (show ((code s-code t:ℤ):ℚ)^2<1 by linarith)
    have z : (code s-code t)^2=0 := by have := sq_nonneg (code s-code t); omega
    rw [pow_two,mul_eq_zero] at z
    have h := sub_eq_zero.mp (z.elim id id)
    exact (Fintype.equivFin I).injective (Fin.ext (Int.natCast_inj.mp h))
  · rintro rfl
    norm_num

theorem signed_probes (s t : Half k m) :
    (0<(stack (topProbe s) (bottomProbe t)).permanent) ↔ 0<(∑ j,signedLeft s j*signedRight t j) := by
  rw [three_sign_terms,test_matrix]
  by_cases eq : s=t <;> simp [eq]

theorem balanced_batch {n : ℕ} (hn : 4≤n) {T : Type*} [Fintype T]
    (L : T → Top n n → Face → ℚ) (R : T → Bottom n n → Face → ℚ)
    (eq : ∀ A B, (stack A B).permanent=∑ t, ∑ j,L t A j*R t B j) :
    4^n<n*(Fintype.card T*64^3) := by
  have h := batch_budget L R eq
  have bound : n.centralBinom≤Fintype.card T*64^3 := by
    simpa [Nat.centralBinom,two_mul,Face,Address] using h
  exact (Nat.four_pow_lt_mul_centralBinom n hn).trans_le (Nat.mul_le_mul_left n bound)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceCutDecision
