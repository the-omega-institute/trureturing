/- GID: D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic transport and forbidden subgroup of the relative trace-one set. -/


import D5.S3.Geometry.FiniteGeometry.TraceOneRelativeDifferenceSet
import D5.S3.Geometry.FiniteGeometry.AlexeevMixonConstruction15
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Cyclic relative difference sets from relative trace one -/

noncomputable section
set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet

open TraceOneRelativeDifferenceSet
open AlexeevMixonConstruction15 (scalarUnits)

variable (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E]
variable {N : ℕ} (e : Multiplicative (ZMod N) ≃* Eˣ)

/-- The norm exponent, expressed using the actual field cardinalities. -/
def step : ℕ := (Nat.card E - 1) / (Nat.card F - 1)

/-- Pull back the same relative trace-one unit set along one cyclic equivalence. -/
def cyclicSet : Set (ZMod N) := {i | e (Multiplicative.ofAdd i) ∈ traceOne F E}

/-- Ordered pairs of exponents from the same trace-one set. -/
def TracePair := {p : ZMod N × ZMod N // p.1 ∈ cyclicSet F E e ∧ p.2 ∈ cyclicSet F E e}

/-- The common map for cyclic difference counts and projected counts. -/
def orderedDifference (p : TracePair F E e) : ZMod N := p.val.1 - p.val.2

/-- The fibre of a specified ordered difference. -/
def differenceFiber (s : ZMod N) :=
  {p : TracePair F E e // orderedDifference F E e p = s}

private theorem scalarUnits_mem_range (g : Eˣ) :
    g ∈ scalarUnits F E ↔ (g : E) ∈ Set.range (algebraMap F E) := by
  change (∃ u : Fˣ, Units.map (algebraMap F E).toMonoidHom u = g) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, rfl⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro zero
      exact g.ne_zero (by simpa [zero] using hx.symm)
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩

private theorem norm_power_image (g : Eˣ) :
    (∃ y : Eˣ, y ^ step F E = g) ↔ g ∈ scalarUnits F E := by
  rw [scalarUnits_mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Algebra.norm F (y : E), FiniteField.algebraMap_norm_eq_pow⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro hz
      have := g.ne_zero
      apply this
      simpa [hz] using hc.symm
    obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective F E (Units.mk0 c hc0)
    refine ⟨y, Units.ext ?_⟩
    have hn := congrArg (fun z : Fˣ => algebraMap F E (z : F)) hy
    simpa only [Units.coe_map, Units.val_mk0,
      FiniteField.algebraMap_norm_eq_pow, step, Units.val_pow_eq_pow_val, hc] using hn

/-- The forbidden subgroup is exactly the subgroup of multiples of the norm exponent.
The correspondence follows from the norm map and its surjectivity. -/
theorem forbidden_iff (i : ZMod N) :
    e (Multiplicative.ofAdd i) ∈ scalarUnits F E ↔
      ∃ j : ZMod N, (step F E : ZMod N) * j = i := by
  rw [← norm_power_image F E]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    refine ⟨z.toAdd, ?_⟩
    apply Multiplicative.ofAdd.injective
    apply e.injective
    simpa only [← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd, map_pow] using hy
  · rintro ⟨j, rfl⟩
    refine ⟨e (Multiplicative.ofAdd j), ?_⟩
    simp only [← nsmul_eq_mul, ofAdd_nsmul, map_pow]

private def differenceEquiv (s : ZMod N) :
    differenceFiber F E e s ≃ ratioFiber F E (e (Multiplicative.ofAdd s)) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : ZMod N × ZMod N => p.1 ∈ cyclicSet F E e ∧ p.2 ∈ cyclicSet F E e)
    (fun p => p.1 - p.2 = s)).trans <|
  ((Multiplicative.ofAdd.trans e.toEquiv).prodCongr
    (Multiplicative.ofAdd.trans e.toEquiv)).subtypeEquiv fun p => by
    change ((_ ∧ _) ∧ p.1 - p.2 = s) ↔ (_ ∧ _ ∧
      e (Multiplicative.ofAdd p.1) / e (Multiplicative.ofAdd p.2) =
        e (Multiplicative.ofAdd s))
    rw [← map_div, ← ofAdd_sub, e.injective.eq_iff, and_assoc]
    rfl

open Classical in
/-- Exact ordered difference counts, including degree one and all characteristics. -/
theorem card_differenceFiber (s : ZMod N) :
    Nat.card (differenceFiber F E e s) =
      if s = 0 then Nat.card F ^ (Module.finrank F E - 1)
      else if ∃ j : ZMod N, (step F E : ZMod N) * j = s then 0
      else Nat.card F ^ (Module.finrank F E - 2) := by
  rw [Nat.card_congr (differenceEquiv F E e s), card_ratioFiber]
  have hz : e (Multiplicative.ofAdd s) = 1 ↔ s = 0 := by
    rw [← e.map_one, e.injective.eq_iff]
    rfl
  simp only [hz, ← scalarUnits_mem_range F E, forbidden_iff F E e]

private theorem reduction_zero_iff {M : ℕ} (hMN : M ∣ N) (i : ZMod N) :
    ZMod.castHom hMN (ZMod M) i = 0 ↔ ∃ j : ZMod N, (M : ZMod N) * j = i := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l, by simp⟩
  · rintro ⟨j, hj⟩
    have h := congrArg (ZMod.castHom hMN (ZMod M)) hj
    have hz : (k : ZMod M) = 0 := by
      simpa only [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
        using h.symm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k M).mp hz

include e in
/-- The norm step divides the order of the cyclic exponent group. -/
theorem step_dvd : step F E ∣ N := by
  have hd : Nat.card F - 1 ∣ Nat.card E - 1 := by
    simpa only [Nat.card_units] using
      (Subgroup.card_dvd_of_surjective (f := Units.map (Algebra.norm F (S := E)))
        (FiniteField.unitsMap_norm_surjective F E))
  have hc : Nat.card E - 1 = N := by
    rw [← Nat.card_units]
    exact (Nat.card_congr (Multiplicative.ofAdd.trans e.toEquiv)).symm.trans (Nat.card_zmod N)
  exact ⟨Nat.card F - 1, by rw [← hc, step, Nat.div_mul_cancel hd]⟩

/-- Reduction modulo the forbidden step is injective on the actual trace-one set. -/
theorem reduction_injOn {M : ℕ} (hM : step F E = M) :
    Set.InjOn (ZMod.castHom (hM ▸ step_dvd F E e) (ZMod M))
      (cyclicSet F E e) := by
  classical
  have hMN : M ∣ N := hM ▸ step_dvd F E e
  intro i hi j hj hij
  by_contra hne
  have hn : i - j ≠ 0 := sub_ne_zero.mpr hne
  have hm : ∃ k : ZMod N, (step F E : ZMod N) * k = i - j :=
    hM.symm ▸ (reduction_zero_iff hMN _).mp (by rw [map_sub, hij, sub_self])
  have hc := card_differenceFiber F E e (i - j)
  rw [ite_eq_right hn, ite_eq_left hm] at hc
  have hp : Nonempty (differenceFiber F E e (i - j)) := ⟨⟨⟨(i, j), hi, hj⟩, rfl⟩⟩
  letI : Finite (ZMod N) := Finite.of_equiv Eˣ (Multiplicative.ofAdd.trans e.toEquiv).symm
  letI : Finite (differenceFiber F E e (i - j)) := by
    unfold differenceFiber TracePair
    infer_instance
  have : 0 < Nat.card (differenceFiber F E e (i - j)) :=
    @Nat.card_pos _ hp inferInstance
  omega

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (c : ZMod N ≃+ A × B)

/-- Differences with only the first quotient coordinate prescribed. -/
def projectionFiber (s : A) :=
  {p : TracePair F E e // (c (orderedDifference F E e p)).1 = s}

private def projectionEquiv (s : A) : projectionFiber F E e c s ≃
    Σ t : B, differenceFiber F E e (c.symm (s, t)) := by
  let next (p : projectionFiber F E e c s) : B := (c (orderedDifference F E e p.val)).2
  refine (Equiv.sigmaFiberEquiv next).symm.trans (Equiv.sigmaCongrRight fun t => ?_)
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : TracePair F E e => (c (orderedDifference F E e p)).1 = s)
    (fun p => (c (orderedDifference F E e p)).2 = t)).trans ?_
  apply Equiv.subtypeEquivRight
  intro p
  change ((c (orderedDifference F E e p)).1 = s ∧ (c (orderedDifference F E e p)).2 = t) ↔
    orderedDifference F E e p = c.symm (s, t)
  constructor
  · rintro ⟨hs, ht⟩
    apply c.injective
    rw [c.apply_symm_apply]
    exact Prod.ext hs ht
  · intro h
    rw [h, c.apply_symm_apply]
    exact ⟨rfl, rfl⟩

/-- When every lift is off the forbidden subgroup, forgetting one coordinate
adds exactly one identical difference multiplicity for each second coordinate. -/
theorem card_projectionFiber (s : A)
    (hoff : ∀ t : B, ¬ ∃ j : ZMod N,
      (step F E : ZMod N) * j = c.symm (s, t)) :
    Nat.card (projectionFiber F E e c s) =
      Nat.card B * Nat.card F ^ (Module.finrank F E - 2) := by
  classical
  letI : Finite (ZMod N) := Finite.of_equiv Eˣ (Multiplicative.ofAdd.trans e.toEquiv).symm
  letI : Finite B := Finite.of_injective (fun b : B => c.symm (0, b))
    (fun _ _ h => congrArg Prod.snd (c.symm.injective h))
  let : Fintype B := Fintype.ofFinite B
  letI (t : B) : Finite (differenceFiber F E e (c.symm (s, t))) := by
    unfold differenceFiber TracePair
    infer_instance
  rw [Nat.card_congr (projectionEquiv F E e c s), Nat.card_sigma]
  have ht (t : B) : Nat.card (differenceFiber F E e (c.symm (s, t))) =
      Nat.card F ^ (Module.finrank F E - 2) := by
    rw [card_differenceFiber]
    have hn : c.symm (s, t) ≠ 0 := by
      intro h
      exact hoff t ⟨0, by simp [h]⟩
    rw [ite_eq_right hn, ite_eq_right (hoff t)]
  simp only [ht, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, Nat.cast_id]

end D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet
