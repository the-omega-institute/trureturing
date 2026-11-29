/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: A central character realizes a finite group as the full field automorphism group. -/

import D5.S3.FiniteGroups.CayleyDigraph.Subdivision
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
import Mathlib.GroupTheory.Subgroup.Center
import OmegaBuild.Commands

/-!
# Finite group realization by central character weights

The central character identifies the specified central subgroup with all the
field's scalar roots of unity for the given arity. The quotient acts on the
subdivided Cayley digraph, and the central character supplies the edge
weights and the phases of the lifted action.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRealization

open D5.S3.FiniteGroups.CayleyDigraph
open PairedDigraphEvolutionAlgebra

namespace CentralCharacterWeights

variable {H A : Type*} [Group H] [Monoid A] {C : Subgroup H} [C.Normal]

local notation "π[" N "]" => QuotientGroup.mk' N

/-- The subgroup factor taking the lift `a` to the lift `g` by right multiplication. -/
private def liftCorrection (a g : H) (h : π[C] g = π[C] a) : C :=
  ⟨a⁻¹ * g, (QuotientGroup.eq_one_iff _).mp (by
    change π[C] (a⁻¹ * g) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel])⟩

private theorem lift_mul_correction (a g : H) (h : π[C] g = π[C] a) :
    a * (liftCorrection a g h : H) = g := by
  change a * (a⁻¹ * g) = g
  exact mul_inv_cancel_left a g

variable {s : H ⧸ C → H} (hs : Function.RightInverse s π[C]) (χ : C →* A)

/-- The subgroup correction for left multiplication by `g` at `x`. -/
private def leftCorrection (g : H) (x : H ⧸ C) : C :=
  liftCorrection (s (π[C] g * x)) (g * s x) (by rw [map_mul, hs, hs])

/-- The subgroup correction for right multiplication by the lift of `t` at `x`. -/
private def rightCorrection (x t : H ⧸ C) : C :=
  liftCorrection (s (x * t)) (s x * s t) (by rw [map_mul, hs, hs, hs])

/-- The character of the correction to the lift of `π[C] g * x` after left multiplication by `g`. -/
private def lambda (g : H) (x : H ⧸ C) : A := χ (leftCorrection hs g x)

/-- The character of the correction to the lift of `x * t` after right multiplication by `s t`. -/
private def weight (t x : H ⧸ C) : A := χ (rightCorrection hs x t)

private theorem section_mul_leftCorrection (g : H) (x : H ⧸ C) :
    s (π[C] g * x) * (leftCorrection hs g x : H) = g * s x :=
  lift_mul_correction _ _ _

private theorem section_mul_rightCorrection (x t : H ⧸ C) :
    s (x * t) * (rightCorrection hs x t : H) = s x * s t :=
  lift_mul_correction _ _ _

/-- The left multipliers compose in the order of the left translations. -/
private theorem lambda_mul (g h : H) (x : H ⧸ C) :
    lambda hs χ (g * h) x = lambda hs χ g (π[C] h * x) * lambda hs χ h x := by
  simp only [lambda, ← map_mul]
  apply congrArg χ
  apply Subtype.ext
  change (leftCorrection hs (g * h) x : H) =
    (leftCorrection hs g (π[C] h * x) : H) * (leftCorrection hs h x : H)
  apply mul_left_cancel (a := s (π[C] (g * h) * x))
  rw [section_mul_leftCorrection, map_mul, mul_assoc (π[C] g), ← mul_assoc,
    section_mul_leftCorrection]
  calc
    (g * h) * s x = g * (h * s x) := mul_assoc _ _ _
    _ = g * (s (π[C] h * x) * (leftCorrection hs h x : H)) :=
      congrArg (g * ·) (section_mul_leftCorrection hs h x).symm
    _ = g * s (π[C] h * x) * (leftCorrection hs h x : H) := (mul_assoc _ _ _).symm

variable (hC : C ≤ Subgroup.center H)
include hC

omit [C.Normal] in
private theorem commute_correction (a : H) (c : C) : a * (c : H) = (c : H) * a :=
  Subgroup.mem_center_iff.mp (hC c.property) a

/-- Left multiplication preserves the weighted right-translation edge equation. -/
private theorem weight_mul_lambda (g : H) (x t : H ⧸ C) :
    weight hs χ t x * lambda hs χ g (x * t) =
      lambda hs χ g x * weight hs χ t (π[C] g * x) := by
  simp only [weight, lambda, ← map_mul]
  apply congrArg χ
  apply Subtype.ext
  let r := rightCorrection hs x t
  let l := leftCorrection hs g (x * t)
  let l' := leftCorrection hs g x
  let r' := rightCorrection hs (π[C] g * x) t
  let y := s (π[C] g * (x * t))
  have hy : y = s (π[C] g * x * t) := congrArg s (mul_assoc _ _ _).symm
  change (r : H) * (l : H) = (l' : H) * (r' : H)
  apply mul_left_cancel (a := y)
  calc
    y * ((r : H) * (l : H)) = y * ((l : H) * (r : H)) := by
      rw [commute_correction hC (l : H) r]
    _ = g * (s (x * t) * (r : H)) := by
      rw [← mul_assoc, show y * (l : H) = g * s (x * t) from section_mul_leftCorrection hs g _,
        mul_assoc]
    _ = (g * s x) * s t := by
      rw [show s (x * t) * (r : H) = s x * s t from section_mul_rightCorrection hs x t, mul_assoc]
    _ = (s (π[C] g * x) * (l' : H)) * s t := by
      rw [show s (π[C] g * x) * (l' : H) = g * s x from section_mul_leftCorrection hs g x]
    _ = (s (π[C] g * x) * s t) * (l' : H) := by
      rw [mul_assoc, ← commute_correction hC (s t) l', ← mul_assoc]
    _ = y * ((l' : H) * (r' : H)) := by
      rw [hy, commute_correction hC (l' : H) r', ← mul_assoc,
        show s (π[C] g * x * t) * (r' : H) = s (π[C] g * x) * s t from
          section_mul_rightCorrection hs (π[C] g * x) t]

/-- A central subgroup element acts by its character at every quotient element. -/
private theorem lambda_central (c : C) (x : H ⧸ C) : lambda hs χ (c : H) x = χ c := by
  apply congrArg χ
  apply Subtype.ext
  have hc : π[C] (c : H) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
  apply mul_left_cancel (a := s (π[C] (c : H) * x))
  rw [show s (π[C] (c : H) * x) * (leftCorrection hs (c : H) x : H) =
    (c : H) * s x from section_mul_leftCorrection hs _ x, hc, one_mul, commute_correction hC]

end CentralCharacterWeights

open CentralCharacterWeights

variable {H : Type*} [Group H] (C : Subgroup H)

local notation "π" => QuotientGroup.mk' C

section QuotientSection

variable [C.Normal]

private def lift (x : H ⧸ C) : H := by
  classical
  exact if x = 1 then 1 else Function.surjInv (QuotientGroup.mk'_surjective C) x

private theorem lift_quotient : Function.RightInverse (lift C) π := by
  intro x
  classical
  by_cases hx : x = 1
  · simp [lift, hx]
  · simp [lift, hx, Function.surjInv_eq]

end QuotientSection

variable [Finite H]

private def code (label : Option (H ⧸ C)) : ℕ :=
  letI := Fintype.ofFinite (Option (H ⧸ C))
  (Fintype.equivFin (Option (H ⧸ C)) label).val

private theorem code_injective : Function.Injective (code C) :=
  fun _ _ h => (@Fintype.equivFin (Option (H ⧸ C)) (Fintype.ofFinite _)).injective (Fin.ext h)

/-- The quotient subdivision, with both ordinary and extra identity labels. -/
abbrev Vertices := Subdivision.Vertex (code C)

local instance : Fintype (Vertices C) := Fintype.ofFinite _

section Action

variable [C.Normal] {K : Type*} [Field K] {m : ℕ}
variable (χ : C ≃* rootsOfUnity (m - 1) K)

private def edgeWeight (v u : Vertices C) : K :=
  match v, u with
  | .internal x label _, .core _ =>
      ((weight (lift_quotient C) χ.toMonoidHom (Subdivision.labelValue label) x).val : K)
  | _, _ => 1

def weights (v u : Vertices C) : K := by
  classical
  exact if Subdivision.adj v u then edgeWeight C χ v u else 0

theorem weights_support (v u : Vertices C) :
    weights C χ v u ≠ 0 ↔ Subdivision.adj v u := by
  classical
  have hnonzero : edgeWeight C χ v u ≠ 0 := by
    cases v <;> cases u
    · exact one_ne_zero
    · exact one_ne_zero
    · exact Units.ne_zero _
    · exact one_ne_zero
  by_cases h : Subdivision.adj v u <;> simp [weights, h, hnonzero]

private def source : Vertices C → H ⧸ C
  | .core x => x
  | .internal x _ _ => x

private def graphAction : H →* GraphAut (Subdivision.adj (code := code C)) :=
  (Subdivision.autEquiv (code_injective C)).toMonoidHom.comp π

private theorem graphAction_apply (g : H) (v : Vertices C) :
    (graphAction C g).val v = Subdivision.translateVertex (π g) v := rfl

private def phase (g : H) (v : Vertices C) : rootsOfUnity (m - 1) K :=
  lambda (lift_quotient C) χ.toMonoidHom g (source C v)

private theorem weights_mul_phase (hC : C ≤ Subgroup.center H) (g : H) (v u : Vertices C) :
    weights C χ v u * ((phase C χ g u).val : K) =
      ((phase C χ g v).val : K) *
        weights C χ ((graphAction C g).val v) ((graphAction C g).val u) := by
  classical
  have hpres := (graphAction C g).property v u
  by_cases h : Subdivision.adj v u
  · rw [weights, ite_eq_left h, weights, ite_eq_left (hpres.mpr h)]
    cases v with
    | core x =>
      obtain ⟨label, rfl⟩ := h
      simp [edgeWeight, phase, source, graphAction_apply, Subdivision.entry,
        Subdivision.translateVertex]
    | internal x label i =>
      change u = Subdivision.advance x label i at h
      subst u
      by_cases hi : i.val = 0
      · simpa [Subdivision.advance, hi, edgeWeight, phase, source, graphAction_apply,
          Subdivision.translateVertex] using
          congrArg (fun ζ : rootsOfUnity (m - 1) K => (ζ.val : K))
            (weight_mul_lambda (lift_quotient C) χ.toMonoidHom hC g x
              (Subdivision.labelValue label))
      · simp [Subdivision.advance, hi, edgeWeight, phase, source, graphAction_apply,
          Subdivision.translateVertex]
  · rw [weights, ite_eq_right h, weights, ite_eq_right (fun hu => h (hpres.mp hu)),
      zero_mul, mul_zero]

def action (hC : C ≤ Subgroup.center H) :
    WeightedPairedDigraphEvolutionAlgebra.GroupAction H
      (Subdivision.adj (code := code C)) (weights C χ) m where
  perm := graphAction C
  phase := phase C χ
  weight_mul_phase := weights_mul_phase C χ hC
  phase_mul g h v := by
    cases v <;> exact lambda_mul (lift_quotient C) χ.toMonoidHom g h _

theorem faithful (hC : C ≤ Subgroup.center H) :
    Function.Injective (action C χ hC).parameters := by
  intro g h heq
  have hp := congrArg (fun t => t.perm.val (.core 1)) heq
  change (Subdivision.Vertex.core (π g * 1) : Vertices C) = .core (π h * 1) at hp
  have hq : π g = π h := by simpa using hp
  have he := congrArg (fun t => t.phase (.core 1)) heq
  change χ (leftCorrection (lift_quotient C) g 1) =
    χ (leftCorrection (lift_quotient C) h 1) at he
  have hc := χ.injective he
  have hg := section_mul_leftCorrection (lift_quotient C) g 1
  have hh := section_mul_leftCorrection (lift_quotient C) h 1
  rw [hq, hc, hh] at hg
  exact (mul_right_cancel hg).symm

/-- Every graph automorphism of the quotient subdivision lifts to the acting group. -/
theorem action_perm_surjective (hC : C ≤ Subgroup.center H) :
    Function.Surjective (action C χ hC).perm := by
  intro σ
  obtain ⟨q, hq⟩ := (Subdivision.autEquiv (code_injective C)).surjective σ
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective C q
  exact ⟨g, (congrArg (Subdivision.autEquiv (code_injective C)) hg).trans hq⟩

/-- Central elements act by the scalar given by the central character. -/
theorem action_scalar (hC : C ≤ Subgroup.center H) (ζ : rootsOfUnity (m - 1) K) :
    ∃ g, (action C χ hC).perm g = 1 ∧ ∀ v, (action C χ hC).phase g v = ζ := by
  obtain ⟨c, hc⟩ := χ.surjective ζ
  have hq : π (c : H) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
  refine ⟨c, ?_, fun v => ?_⟩
  · change Subdivision.autEquiv (code_injective C) (π (c : H)) = 1
    rw [hq, map_one]
  · exact (lambda_central (lift_quotient C) χ.toMonoidHom hC c (source C v)).trans hc

end Action

variable {K : Type*} [Field K] {m : ℕ}

/-- The diagonal paired product with weights from the central character. -/
def product (hC : C ≤ Subgroup.center H) (χ : C ≃* rootsOfUnity (m - 1) K) :
    MultilinearMap K (fun _ : Fin m => Coordinates K (Vertices C)) (Coordinates K (Vertices C)) :=
  letI : C.Normal := Subgroup.normal_of_le_center hC
  WeightedPairedDigraphEvolutionAlgebra.product (weights C χ) m

/-- The coordinate model over an extension field, with the same tagged basis
and all structure coefficients mapped from the base field. -/
def productOver (L : Type*) [Field L] [Algebra K L]
    (hC : C ≤ Subgroup.center H) (χ : C ≃* rootsOfUnity (m - 1) K) :
    MultilinearMap L (fun _ : Fin m => Coordinates L (Vertices C)) (Coordinates L (Vertices C)) :=
  letI : C.Normal := Subgroup.normal_of_le_center hC
  WeightedPairedDigraphEvolutionAlgebra.product (fun v u => algebraMap K L (weights C χ v u)) m

/-- The realized product is simple over each extension field in the coordinate
model obtained by mapping the weights along the field embedding. -/
theorem simple_over (L : Type*) [Field L] [Algebra K L]
    (hC : C ≤ Subgroup.center H) (χ : C ≃* rootsOfUnity (m - 1) K) (hm : 2 ≤ m) :
    WeightedPairedDigraphEvolutionAlgebra.IsSimple (productOver C L hC χ) := by
  let : C.Normal := Subgroup.normal_of_le_center hC
  let : Nonempty (Vertices C) := ⟨.core 1⟩
  apply (WeightedPairedDigraphEvolutionAlgebra.simple_iff hm).2
  intro v u
  refine Relation.ReflTransGen.mono ?_ v u (Subdivision.stronglyConnected v u).to_reflTransGen
  intro a b hab hzero
  exact (weights_support C χ a b).mpr hab
    ((algebraMap K L).injective (hzero.trans (map_zero (algebraMap K L)).symm))

/-- The action exhausts the actual group of product-preserving linear equivalences. -/
def automorphismMulEquiv (hC : C ≤ Subgroup.center H)
    (χ : C ≃* rootsOfUnity (m - 1) K) (hm : 2 ≤ m) :
    H ≃* Aut (product C hC χ) := by
  letI : C.Normal := Subgroup.normal_of_le_center hC
  refine (action C χ hC).automorphismMulEquiv hm Subdivision.adj_irrefl
    (weights_support C χ) (.core 1)
    (fun v => Relation.EqvGen.transGen_le_eqvGen Subdivision.adj (.core 1) v
      (Subdivision.stronglyConnected (.core 1) v))
    (faithful C χ hC) (fun t => action_perm_surjective C χ hC t.perm)
    (action_scalar C χ hC)

end D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRealization
