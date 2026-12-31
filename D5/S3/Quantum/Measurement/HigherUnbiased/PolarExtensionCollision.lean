/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal, mathlib/module/Mathlib.LinearAlgebra.QuadraticForm.Basic]
   utility: none
   digest: Exact intersection of two actual polarized submodule extensions via their common perpendicular directions. -/
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.HigherUnbiased.PolarExtensionCollision

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable (B : E →ₗ[K] E →ₗ[K] K) (U V L M : Submodule K E)

abbrev orth (B : E →ₗ[K] E →ₗ[K] K) (S : Submodule K E) := Submodule.orthogonalBilin B S

theorem orth_le {S T : Submodule K E} (h : S ≤ T) : orth B T ≤ orth B S :=
  fun _ ht _ hs => ht _ (h hs)

theorem extension_intersection
    (hU : U ≤ orth B U) (hV : V ≤ orth B V)
    (hUV : U ⊓ orth B V = ⊥) (hVU : V ⊓ orth B U = ⊥)
    (hL : L ≤ orth B (U ⊔ V)) (hM : M ≤ orth B (U ⊔ V)) :
    (U ⊔ L) ⊓ (V ⊔ M) = L ⊓ M := by
  apply le_antisymm
  · intro x hx
    have hL' : L ≤ orth B V := hL.trans (orth_le B le_sup_right)
    have hM' : M ≤ orth B V := hM.trans (orth_le B le_sup_right)
    have hL'' : L ≤ orth B U := hL.trans (orth_le B le_sup_left)
    have hM'' : M ≤ orth B U := hM.trans (orth_le B le_sup_left)
    have hxV : x ∈ orth B V := (sup_le hV hM') hx.2
    have hxU : x ∈ orth B U := (sup_le hU hL'') hx.1
    obtain ⟨u,hu,l,hl,hul⟩ := Submodule.mem_sup.mp hx.1
    obtain ⟨v,hv,m,hm,hvm⟩ := Submodule.mem_sup.mp hx.2
    have huV : u ∈ orth B V := by
      have hh := (orth B V).sub_mem hxV (hL' hl)
      rw [← hul, add_sub_cancel_right] at hh
      exact hh
    have hvU : v ∈ orth B U := by
      have hh := (orth B U).sub_mem hxU (hM'' hm)
      rw [← hvm, add_sub_cancel_right] at hh
      exact hh
    have hu0 : u = 0 := by
      have hh : u ∈ U ⊓ orth B V := ⟨hu,huV⟩
      rw [hUV] at hh
      simpa using hh
    have hv0 : v = 0 := by
      have hh : v ∈ V ⊓ orth B U := ⟨hv,hvU⟩
      rw [hVU] at hh
      simpa using hh
    constructor
    · rw [hu0, zero_add] at hul
      rw [← hul]
      exact hl
    · rw [hv0, zero_add] at hvm
      rw [← hvm]
      exact hm
  · exact le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)

theorem collision_iff
    (hU : U ≤ orth B U) (hV : V ≤ orth B V)
    (hUV : U ⊓ orth B V = ⊥) (hVU : V ⊓ orth B U = ⊥)
    (hL : L ≤ orth B (U ⊔ V)) (hM : M ≤ orth B (U ⊔ V)) :
    Disjoint (U ⊔ L) (V ⊔ M) ↔ Disjoint L M := by
  rw [disjoint_iff, disjoint_iff, extension_intersection B U V L M hU hV hUV hVU hL hM]


/-- A genuinely totally singular subspace for the given quadratic form. -/
def singular (Q : QuadraticForm K E) (S : Submodule K E) : Prop :=
  ∀ x ∈ S, Q x = 0

def maximalSingular (Q : QuadraticForm K E) (S : Submodule K E) : Prop :=
  singular Q S ∧ ∀ T : Submodule K E, singular Q T → S ≤ T → T ≤ S

theorem singular_le_polar (Q : QuadraticForm K E) {S : Submodule K E}
    (hs : singular Q S) : S ≤ orth Q.polarBilin S := by
  intro x hx y hy
  change QuadraticMap.polar Q y x = 0
  unfold QuadraticMap.polar
  rw [hs _ (S.add_mem hy hx), hs _ hy, hs _ hx]
  simp

theorem singular_extension (Q : QuadraticForm K E) {S : Submodule K E} {v : E}
    (hs : singular Q S) (hv : Q v = 0) (horth : v ∈ orth Q.polarBilin S) :
    singular Q (S ⊔ K ∙ v) := by
  intro x hx
  obtain ⟨u,hu,w,hw,huv⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  have h0 : QuadraticMap.polar Q u v = 0 := horth u hu
  rw [← huv, ← hc, QuadraticMap.map_add Q u (c • v), hs _ hu, Q.map_smul, hv,
    QuadraticMap.polar_smul_right, h0]
  simp

theorem maximal_singular_cross_annihilator (Q : QuadraticForm K E)
    {S T : Submodule K E} (hS : maximalSingular Q S) (hT : singular Q T)
    (hST : S ⊓ T = ⊥) :
    T ⊓ orth Q.polarBilin S = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  have h0 : singular Q (S ⊔ K ∙ v) := singular_extension Q hS.1 (hT _ hv.1) hv.2
  have hsub := hS.2 _ h0 le_sup_left
  have hvS : v ∈ S := hsub (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  have hh : v ∈ S ⊓ T := ⟨hvS,hv.1⟩
  rw [hST] at hh
  exact hh

theorem maximal_singular_collision_iff (Q : QuadraticForm K E)
    {S T A C : Submodule K E}
    (hS : maximalSingular Q S) (hT : maximalSingular Q T)
    (hST : S ⊓ T = ⊥)
    (hA : A ≤ orth Q.polarBilin (S ⊔ T)) (hC : C ≤ orth Q.polarBilin (S ⊔ T)) :
    Disjoint (S ⊔ A) (T ⊔ C) ↔ Disjoint A C := by
  exact collision_iff Q.polarBilin S T A C
    (singular_le_polar Q hS.1) (singular_le_polar Q hT.1)
    (maximal_singular_cross_annihilator Q hT hS.1 (by rw [inf_comm, hST]))
    (maximal_singular_cross_annihilator Q hS hT.1 hST) hA hC

end D5.S3.Quantum.Measurement.HigherUnbiased.PolarExtensionCollision
