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
      FiniteField.algebraMap_norm_eq_pow, Units.val_pow, hc] using hn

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
    simpa only [← nsmul_eq_mul, Multiplicative.ofAdd_nsmul, map_pow] using hy
  · rintro ⟨j, rfl⟩
    refine ⟨e (Multiplicative.ofAdd j), ?_⟩
    simp only [← nsmul_eq_mul, Multiplicative.ofAdd_nsmul, map_pow]

private def differenceEquiv (s : ZMod N) :
    differenceFiber F E e s ≃ ratioFiber F E (e (Multiplicative.ofAdd s)) :=
  ((expEquiv E e).prodCongr (expEquiv E e)).subtypeEquiv fun p => by
    change (_ ∧ _ ∧ p.1 - p.2 = s) ↔ (_ ∧ _ ∧
      e (Multiplicative.ofAdd p.1) / e (Multiplicative.ofAdd p.2) =
        e (Multiplicative.ofAdd s))
    rw [← map_div, ← Multiplicative.ofAdd_sub, e.injective.eq_iff]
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
  rw [hz, forbidden_iff F E e]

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
    have hz : (k : ZMod M) = 0 := by simpa using h.symm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k M).mp hz

/-- Reduction modulo the forbidden step is injective on the actual trace-one set. -/
theorem reduction_injOn (hMN : step F E ∣ N) :
    Set.InjOn (ZMod.castHom hMN (ZMod (step F E))) (cyclicSet F E e) := by
  classical
  intro i hi j hj hij
  by_contra hne
  have hn : i - j ≠ 0 := sub_ne_zero.mpr hne
  have hm : ∃ k : ZMod N, (step F E : ZMod N) * k = i - j :=
    (reduction_zero_iff hMN _).mp (by rw [map_sub, hij, sub_self])
  have hc := card_differenceFiber F E e (i - j)
  rw [ite_eq_right hn, ite_eq_left hm] at hc
  have hp : Nonempty (differenceFiber F E e (i - j)) := ⟨⟨(i, j), hi, hj, rfl⟩⟩
  have : 0 < Nat.card (differenceFiber F E e (i - j)) :=
    @Nat.card_pos _ hp inferInstance
  omega

end D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet
