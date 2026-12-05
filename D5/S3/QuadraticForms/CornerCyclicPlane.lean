/- GID: D5/S3/QuadraticForms/CornerCyclicPlane
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/CornerCyclicPlane
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.BilinearForm.Orthogonal]
   utility: none
   digest: A fixed-point-free binary rotation of order three polarizes the invariant alternating form and splits off a stable symplectic plane. -/

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

open LinearMap (BilinForm add_apply)

namespace D5.S3.QuadraticForms.CornerCyclicPlane

set_option autoImplicit false

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (B : LinearMap.BilinForm (ZMod 2) V) (T : V ≃ₗ[ZMod 2] V)

/-- The quadratic readout determined by the alternating form and the rotation. -/
def refinement (x : V) : ZMod 2 := B x (T x)
private theorem cycle_sum (hthree : ∀ x, T (T (T x)) = x)
    (hfix : ∀ x, T x = x → x = 0) (x : V) : T (T x) = x + T x := by
  have hz : x + T x + T (T x) = 0 := hfix _ (by simp only [map_add, hthree]; abel)
  calc
    T (T x) = T (T x) + ((x + T x) + (x + T x)) := by rw [ZModModule.add_self, add_zero]
    _ = (x + T x + T (T x)) + (x + T x) := by abel
    _ = _ := by rw [hz, zero_add]

/-- Polarization recovers the original alternating form. -/
theorem refinement_add (halt : B.IsAlt) (hiso : ∀ x y, B (T x) (T y) = B x y)
    (hthree : ∀ x, T (T (T x)) = x) (hfix : ∀ x, T x = x → x = 0) (x y : V) :
    refinement B T (x+y) = refinement B T x + refinement B T y + B x y := by
  have hk := hiso x (T y)
  rw [cycle_sum T hthree hfix, map_add, hiso] at hk
  simp only [refinement, map_add, add_apply]
  rw [← hk, ← halt.neg_eq (T x) y]
  abel
private theorem exists_unit [Nontrivial V] (halt : B.IsAlt) (hB : B.Nondegenerate)
    (hiso : ∀ x y, B (T x) (T y) = B x y)
    (hthree : ∀ x, T (T (T x)) = x) (hfix : ∀ x, T x = x → x = 0) :
    ∃ x, refinement B T x = 1 := by
  by_contra! hn
  have hz (v : V) : refinement B T v = 0 := by
    have h : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    exact h _ (hn v)
  apply hB.ne_zero
  ext x y
  have hp := refinement_add B T halt hiso hthree hfix x y
  simpa [hz] using hp.symm

private theorem span_stable (hthree : ∀ x, T (T (T x)) = x)
    (hfix : ∀ x, T x = x → x = 0) (x : V)
    (z : V) (hz : z ∈ Submodule.span (ZMod 2) ({x,T x} : Set V)) :
    T z ∈ Submodule.span (ZMod 2) ({x,T x} : Set V) := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [map_add, map_smul, map_smul, cycle_sum T hthree hfix]
  have hx : x ∈ Submodule.span (ZMod 2) ({x,T x} : Set V) := Submodule.subset_span (by simp)
  have hy : T x ∈ Submodule.span (ZMod 2) ({x,T x} : Set V) := Submodule.subset_span (by simp)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy)
    (Submodule.smul_mem _ _ (Submodule.add_mem _ hx hy))

/-- A nonzero binary symplectic space splits into a stable nondegenerate plane
and its stable nondegenerate orthogonal complement. -/
theorem split_plane [FiniteDimensional (ZMod 2) V] [Nontrivial V]
    (halt : B.IsAlt) (hB : B.Nondegenerate)
    (hiso : ∀ x y, B (T x) (T y) = B x y)
    (hthree : ∀ x, T (T (T x)) = x) (hfix : ∀ x, T x = x → x = 0) :
    ∃ x : V, refinement B T x = 1 ∧
      let W := Submodule.span (ZMod 2) ({x,T x} : Set V)
      Module.finrank (ZMod 2) W = 2 ∧ (B.restrict W).Nondegenerate ∧
      IsCompl W (B.orthogonal W) ∧ (B.restrict (B.orthogonal W)).Nondegenerate ∧
      (∀ z ∈ W, T z ∈ W) ∧ (∀ z ∈ B.orthogonal W, T z ∈ B.orthogonal W) := by
  obtain ⟨x,hx⟩ := exists_unit B T halt hB hiso hthree hfix
  refine ⟨x,hx,?_⟩
  let W := Submodule.span (ZMod 2) ({x,T x} : Set V)
  have hxy : B x (T x) = 1 := hx
  have hyx : B (T x) x = 1 := by rw [← halt.neg_eq, hxy, ZMod.neg_eq_self_mod_two]
  have hxW : x ∈ W := Submodule.subset_span (by simp)
  have hyW : T x ∈ W := Submodule.subset_span (by simp)
  have hdis : Disjoint W (B.orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro z hz ho
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
    have h₁ := ho x hxW
    have h₂ := ho (T x) hyW
    simp [hxy, hyx, halt.self_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  have hn := B.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl hdis
  have hc := B.isCompl_orthogonal_of_restrict_nondegenerate halt.isRefl hn
  have hdim : Module.finrank (ZMod 2) W = 2 := by
    have hind : LinearIndependent (ZMod 2) (![x,T x] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]
      intro c h i
      rw [Fin.sum_univ_two] at h
      have ha := congrArg (B (T x)) h
      have hb := congrArg (B x) h
      simp [hyx, hxy, halt.self_eq_zero] at ha hb
      fin_cases i <;> assumption
    have hr : Set.range (![x, T x] : Fin 2 → V) = {x, T x} :=
      Matrix.range_cons_cons_empty x (T x) ![]
    have hd := finrank_span_eq_card hind
    rw [hr] at hd
    simpa [W] using hd
  refine ⟨hdim,hn,hc,?_,span_stable T hthree hfix x,?_⟩
  · apply B.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl
    rw [B.orthogonal_orthogonal hB halt.isRefl]
    exact hdis.symm
  · intro z hz y hy
    rw [← hthree y, hiso]
    exact hz _ (span_stable T hthree hfix x _ (span_stable T hthree hfix x _ hy))
end D5.S3.QuadraticForms.CornerCyclicPlane
