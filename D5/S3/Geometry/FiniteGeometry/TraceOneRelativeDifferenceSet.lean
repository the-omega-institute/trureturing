/- GID: D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative trace-one fibers and their ordered unit ratios over arbitrary finite fields. -/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Ring

/-! # Relative trace-one fibers and ordered ratios -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace D5.S3.Geometry.FiniteGeometry.TraceOneRelativeDifferenceSet

open Module

variable (F E : Type*) [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]

/-- The actual pair of relative trace forms, including zero targets. -/
def jointTrace (a : E) : E →ₗ[F] F × F :=
  (Algebra.trace F E).prod ((Algebra.trace F E).comp (LinearMap.mulLeft F a))

/-- The trace-one set lies in the multiplicative group of the extension. -/
def traceOne : Set Eˣ := {x | Algebra.trace F E (x : E) = 1}

/-- Ordered pairs in the same trace-one set, with the indicated ratio. -/
def ratioFiber (g : Eˣ) :=
  {p : Eˣ × Eˣ // p.1 ∈ traceOne F E ∧ p.2 ∈ traceOne F E ∧ p.1 / p.2 = g}

omit [Finite F] in
private theorem card_linear_fiber {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Finite V] [Module.Finite F V]
    (L : V →ₗ[F] W) (hL : Function.Surjective L) (w : W) :
    Nat.card {v : V // L v = w} = Nat.card F ^ (finrank F V - finrank F W) := by
  have hc := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective
    (f := L.toAddMonoidHom) hL w)
  change Nat.card {v : V // L v = w} = Nat.card (LinearMap.ker L) at hc
  rw [hc, Module.natCard_eq_pow_finrank (K := F)]
  congr 1
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at hr
  omega

/-- Outside the embedded base field the two trace forms attain every pair of targets.
The proof uses trace nondegeneracy, so it also covers characteristic dividing the degree. -/
theorem jointTrace_surjective (a : E) (ha : a ∉ Set.range (algebraMap F E)) :
    Function.Surjective (jointTrace F E a) := by
  let T := Algebra.trace F E
  let U := T.comp (LinearMap.mulLeft F a)
  obtain ⟨t, ht⟩ := Algebra.trace_surjective F E 1
  have hv : ∃ v : E, T v = 0 ∧ U v ≠ 0 := by
    by_contra! h
    have hall (y : E) : T ((a - algebraMap F E (U t)) * y) = 0 := by
      have hz : T (y - T y • t) = 0 := by simp [map_sub, map_smul, ht, T]
      have he := h (y - T y • t) hz
      have hu : U y = T y * U t := by
        simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using he
      rw [sub_mul]
      rw [map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul]
      change U y - U t * T y = 0
      rw [hu, mul_comm, sub_self]
    have he : a - algebraMap F E (U t) = 0 :=
      (traceForm_nondegenerate F E).1 _ hall
    exact ha ⟨U t, (sub_eq_zero.mp he).symm⟩
  obtain ⟨v, hv, hvu⟩ := hv
  rintro ⟨u, w⟩
  refine ⟨u • t + ((w - u * U t) / U v) • v, ?_⟩
  apply Prod.ext
  · change T _ = u
    simp [map_add, map_smul, ht, hv, T]
  · change U _ = w
    simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hvu]
    ring

open Classical in
/-- Exact cardinalities of all affine joint trace fibers, with all base-compatible,
incompatible and off-base cases and with no lower bound on the relative degree. -/
theorem card_jointTrace_fiber (a : E) (u v : F) :
    Nat.card {y : E // jointTrace F E a y = (u, v)} =
      if h : ∃ c : F, algebraMap F E c = a then
        if v = h.choose * u then Nat.card F ^ (finrank F E - 1) else 0
      else Nat.card F ^ (finrank F E - 2) := by
  classical
  split_ifs with hb hv
  · have ha := hb.choose_spec
    have he : {y : E // jointTrace F E a y = (u, v)} ≃
        {y : E // Algebra.trace F E y = u} :=
      Equiv.subtypeEquivRight fun y => by
        change ((Algebra.trace F E y, Algebra.trace F E (a * y)) = (u, v)) ↔
          Algebra.trace F E y = u
        rw [Prod.mk.injEq, ← ha, ← Algebra.smul_def, map_smul, smul_eq_mul]
        exact ⟨And.left, fun h => ⟨h, by rw [h, hv]⟩⟩
    rw [Nat.card_congr he, card_linear_fiber F _ (Algebra.trace_surjective F E), finrank_self]
  · have : IsEmpty {y : E // jointTrace F E a y = (u, v)} := by
      refine ⟨fun y => hv ?_⟩
      have h := congrArg Prod.snd y.property
      have h' := congrArg Prod.fst y.property
      change Algebra.trace F E (a * y.val) = v at h
      change Algebra.trace F E y.val = u at h'
      have hmul (z : E) : Algebra.trace F E (a * z) =
          hb.choose * Algebra.trace F E z := by
        calc
          Algebra.trace F E (a * z) =
              Algebra.trace F E (algebraMap F E hb.choose * z) :=
            congrArg (fun b : E => Algebra.trace F E (b * z)) hb.choose_spec.symm
          _ = _ := by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [hmul, h'] at h
      exact h.symm
    exact Nat.card_of_isEmpty
  · rw [card_linear_fiber F _ (jointTrace_surjective F E a hb), finrank_prod,
      finrank_self]

private def traceOneEquiv : traceOne F E ≃ {y : E // Algebra.trace F E y = 1} where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨Units.mk0 y.val (by intro h; simpa [h] using y.property), y.property⟩
  left_inv x := by apply Subtype.ext; apply Units.ext; rfl
  right_inv y := rfl

/-- Every finite relative extension has exactly q^(m-1) trace-one units. -/
theorem card_traceOne : Nat.card (traceOne F E) = Nat.card F ^ (finrank F E - 1) := by
  rw [Nat.card_congr (traceOneEquiv F E),
    card_linear_fiber F _ (Algebra.trace_surjective F E), finrank_self]

private def ratioEquiv (g : Eˣ) : ratioFiber F E g ≃
    {y : E // jointTrace F E (g : E) y = (1, 1)} where
  toFun p := ⟨p.val.2, by
    apply Prod.ext
    · exact p.property.2.1
    · change Algebra.trace F E ((g : E) * (p.val.2 : E)) = 1
      have h : g * p.val.2 = p.val.1 := (div_eq_iff_eq_mul).mp p.property.2.2 |>.symm
      simpa only [← Units.val_mul, h] using
        (show Algebra.trace F E (p.val.1 : E) = 1 from p.property.1)⟩
  invFun y :=
    let z := Units.mk0 y.val (by
      intro h
      have ht := congrArg Prod.fst y.property
      simp [jointTrace, h] at ht)
    ⟨(g * z, z), by
      refine ⟨?_, ?_, by simp⟩
      · exact congrArg Prod.snd y.property
      · exact congrArg Prod.fst y.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change g * Units.mk0 _ _ = p.val.1
      simpa using ((div_eq_iff_eq_mul).mp p.property.2.2).symm
    · apply Units.ext; rfl
  right_inv y := rfl

open Classical in
/-- All ordered ratios of the actual trace-one set. The embedded base-field test is
an equality of elements, not an assumed subgroup cardinality. -/
theorem card_ratioFiber (g : Eˣ) :
    Nat.card (ratioFiber F E g) =
      if g = 1 then Nat.card F ^ (finrank F E - 1)
      else if (g : E) ∈ Set.range (algebraMap F E) then 0
      else Nat.card F ^ (finrank F E - 2) := by
  classical
  rw [Nat.card_congr (ratioEquiv F E g), card_jointTrace_fiber]
  by_cases hg : g = 1
  · subst g
    have hb : ∃ c : F, algebraMap F E c = (1 : E) := ⟨1, map_one _⟩
    simp only [Units.val_one]
    rw [dite_eq_left hb]
    simp only [ite_true]
    simp
  · rw [ite_eq_right hg]
    by_cases hb : ∃ c : F, algebraMap F E c = (g : E)
    · rw [dite_eq_left hb, ite_eq_left (show (g : E) ∈ Set.range (algebraMap F E) from hb)]
      have hv : ¬ (1 : F) = hb.choose * 1 := by
        intro hv
        have hc : hb.choose = 1 := by simpa using hv.symm
        apply hg
        apply Units.ext
        simpa [hc] using hb.choose_spec.symm
      rw [ite_eq_right hv]
    · rw [dite_eq_right hb, ite_eq_right (show (g : E) ∉ Set.range (algebraMap F E) from hb)]

end D5.S3.Geometry.FiniteGeometry.TraceOneRelativeDifferenceSet
