/- GID: D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic transport and forbidden subgroup of the relative trace-one set. -/

module

public import D5.S3.Geometry.FiniteGeometry.TraceOneRelativeDifferenceSet
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Cyclic relative difference sets from relative trace one -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet

open TraceOneRelativeDifferenceSet

variable (F E : Type*) [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
variable {N : ℕ} (e : Multiplicative (ZMod N) ≃* Eˣ)

/-- The norm exponent, expressed using the actual field cardinalities. -/
def step : ℕ := (Nat.card E - 1) / (Nat.card F - 1)

/-- Pull back the same relative trace-one unit set along one cyclic equivalence. -/
def cyclicSet : Set (ZMod N) := {i | e (Multiplicative.ofAdd i) ∈ traceOne F E}

/-- Ordered differences of the pulled-back trace-one set. -/
def differenceFiber (s : ZMod N) :=
  {p : ZMod N × ZMod N // p.1 ∈ cyclicSet F E e ∧
    p.2 ∈ cyclicSet F E e ∧ p.1 - p.2 = s}

private def expEquiv : ZMod N ≃ Eˣ where
  toFun i := e (Multiplicative.ofAdd i)
  invFun x := (e.symm x).toAdd
  left_inv i := by simp
  right_inv x := by simp

omit [Finite F] in
private theorem norm_power_image (g : Eˣ) :
    (∃ y : Eˣ, y ^ step F E = g) ↔ (g : E) ∈ Set.range (algebraMap F E) := by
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
    ((e (Multiplicative.ofAdd i) : Eˣ) : E) ∈ Set.range (algebraMap F E) ↔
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
  ((expEquiv E e).prodCongr (expEquiv E e)).subtypeEquiv fun p => by
    change (_ ∧ _ ∧ p.1 - p.2 = s) ↔ (_ ∧ _ ∧
      e (Multiplicative.ofAdd p.1) / e (Multiplicative.ofAdd p.2) =
        e (Multiplicative.ofAdd s))
    rw [← map_div, ← ofAdd_sub, e.injective.eq_iff]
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
  simp only [hz, forbidden_iff F E e]

/-- Cardinality is preserved by the same exponent equivalence. -/
theorem card_cyclicSet : Nat.card (cyclicSet F E e) =
    Nat.card F ^ (Module.finrank F E - 1) := by
  have h := Nat.card_congr ((expEquiv E e).subtypeEquiv
    (p := fun i => i ∈ cyclicSet F E e) (q := fun x => x ∈ traceOne F E)
    (fun _ => Iff.rfl))
  exact h.trans (card_traceOne F E)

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
    exact (Nat.card_congr (expEquiv E e)).symm.trans (Nat.card_zmod N)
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
  have hp : Nonempty (differenceFiber F E e (i - j)) := ⟨⟨(i, j), hi, hj, rfl⟩⟩
  letI : Finite (ZMod N) := Finite.of_equiv Eˣ (expEquiv E e).symm
  letI : Finite (differenceFiber F E e (i - j)) := by
    unfold differenceFiber
    infer_instance
  have : 0 < Nat.card (differenceFiber F E e (i - j)) :=
    @Nat.card_pos _ hp inferInstance
  omega

include e in
/-- The forbidden subgroup has exactly as many elements as the base unit group. -/
theorem card_forbidden :
    Nat.card {i : ZMod N // ∃ j : ZMod N, (step F E : ZMod N) * j = i} =
      Nat.card F - 1 := by
  let u : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hu : Function.Injective u := Units.map_injective (algebraMap F E).injective
  have hbase (g : Eˣ) : g ∈ u.range ↔ (g : E) ∈ Set.range (algebraMap F E) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hz
        exact g.ne_zero (by simpa [hz] using hc.symm)
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
  have h := Nat.card_congr ((expEquiv E e).subtypeEquiv
    (p := fun i => ∃ j : ZMod N, (step F E : ZMod N) * j = i)
    (q := fun g => g ∈ u.range) (fun i => by
      exact (forbidden_iff F E e i).symm.trans (hbase _).symm))
  rw [h, ← Nat.card_congr (MonoidHom.ofInjective hu).toEquiv, Nat.card_units]

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (c : ZMod N ≃+ A × B)

/-- Joint quotient differences retain both coordinates of one cyclic difference. -/
def jointFiber (s : A) (t : B) :=
  {p : ZMod N × ZMod N // p.1 ∈ cyclicSet F E e ∧
    p.2 ∈ cyclicSet F E e ∧ c (p.1 - p.2) = (s, t)}

/-- Differences with only the first quotient coordinate prescribed. -/
def projectionFiber (s : A) :=
  {p : ZMod N × ZMod N // p.1 ∈ cyclicSet F E e ∧
    p.2 ∈ cyclicSet F E e ∧ (c (p.1 - p.2)).1 = s}

/-- A joint coordinate fibre is the original difference fibre at its unique lift. -/
theorem card_jointFiber (s : A) (t : B) :
    Nat.card (jointFiber F E e c s t) =
      Nat.card (differenceFiber F E e (c.symm (s, t))) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  change (_ ∧ _ ∧ c (p.1 - p.2) = (s, t)) ↔
    (_ ∧ _ ∧ p.1 - p.2 = c.symm (s, t))
  have h : c (p.1 - p.2) = (s, t) ↔ p.1 - p.2 = c.symm (s, t) := by
    constructor
    · intro h
      exact c.injective (h.trans (c.apply_symm_apply _).symm)
    · rintro h
      rw [h, c.apply_symm_apply]
  exact and_congr_right fun _ => and_congr_right fun _ => h

private def projectionEquiv (s : A) : projectionFiber F E e c s ≃
    Σ t : B, jointFiber F E e c s t where
  toFun p := ⟨(c (p.val.1 - p.val.2)).2,
    ⟨p.val, p.property.1, p.property.2.1, Prod.ext p.property.2.2 rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.1, p.2.property.2.1,
    congrArg Prod.fst p.2.property.2.2⟩
  left_inv p := rfl
  right_inv p := by
    rcases p with ⟨t, p, h⟩
    dsimp
    have ht := congrArg Prod.snd h.2.2
    dsimp at ht
    cases ht
    rfl

/-- When every lift is off the forbidden subgroup, forgetting one coordinate
adds exactly one identical difference multiplicity for each second coordinate. -/
theorem card_projectionFiber [Finite B] (s : A)
    (hoff : ∀ t : B, ¬ ∃ j : ZMod N,
      (step F E : ZMod N) * j = c.symm (s, t)) :
    Nat.card (projectionFiber F E e c s) =
      Nat.card B * Nat.card F ^ (Module.finrank F E - 2) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  letI : Finite (ZMod N) := Finite.of_equiv Eˣ (expEquiv E e).symm
  letI (t : B) : Finite (jointFiber F E e c s t) := by
    unfold jointFiber
    infer_instance
  rw [Nat.card_congr (projectionEquiv F E e c s), Nat.card_sigma]
  have ht (t : B) : Nat.card (jointFiber F E e c s t) =
      Nat.card F ^ (Module.finrank F E - 2) := by
    rw [card_jointFiber, card_differenceFiber]
    have hn : c.symm (s, t) ≠ 0 := by
      intro h
      exact hoff t ⟨0, by simp [h]⟩
    rw [ite_eq_right hn, ite_eq_right (hoff t)]
  simp only [ht, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, Nat.cast_id]

end D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet
