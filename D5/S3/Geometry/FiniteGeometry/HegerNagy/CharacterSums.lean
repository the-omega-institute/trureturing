/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound characteristic-two character sums by their second moment. -/

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section TraceQuotient

open Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace ArcTrace

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

local instance : Algebra (ZMod 2) F := ZMod.algebra _ _

def tr (x : F) : ZMod 2 := Algebra.trace (ZMod 2) F x

def sign (x : F) : ℤ := if tr x = 0 then 1 else -1

theorem tr_sq (x : F) : tr (x ^ 2) = tr x := by
  unfold tr
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  have he : e x = x ^ 2 := by
    change x ^ Fintype.card (ZMod 2) = x ^ 2
    rw [ZMod.card]
  rw [← he]
  exact Algebra.trace_eq_of_algEquiv e x

theorem tr_add (x y : F) : tr (x + y) = tr x + tr y := map_add _ _ _

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  rcases show x.val = 0 ∨ x.val = 1 by omega with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h0))
  · exact Or.inr (ZMod.val_injective 2 (h1.trans (by decide)))

theorem tr_surj : Function.Surjective (tr : F → ZMod 2) := by
  have H := (traceForm_nondegenerate (ZMod 2) F).1 (1 : F)
  have hn : ∃ x : F, tr x ≠ 0 := by
    by_contra! hz
    apply (one_ne_zero : (1 : F) ≠ 0)
    apply H
    intro x
    simpa only [Algebra.traceForm_apply, one_mul, tr] using hz x
  obtain ⟨x, hx⟩ := hn
  intro y
  rcases zmod2_cases y with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨x, (zmod2_cases _).resolve_left hx⟩

theorem neg_eq_self (x : F) : -x = x := by
  have h : x + x = 0 := by
    rw [← two_mul, show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]
  exact neg_eq_of_add_eq_zero_left h

def asMap : F →+ F where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' x y := by
    rw [add_sq, show (2 : F) = 0 from CharP.cast_eq_zero F 2]
    ring

theorem as_zero_iff (x : F) : asMap x = 0 ↔ x = 0 ∨ x = 1 := by
  change x ^ 2 + x = 0 ↔ _
  rw [show x ^ 2 + x = x * (x + 1) by ring, mul_eq_zero]
  simp [add_eq_zero_iff_eq_neg, neg_eq_self]

private theorem as_card_ker : Nat.card (asMap : F →+ F).ker = 2 := by
  classical
  let e : (asMap : F →+ F).ker ≃ Fin 2 :=
    { toFun := fun x => if (x : F) = 0 then 0 else 1
      invFun := fun i => if i = 0 then ⟨0, (as_zero_iff _).2 (Or.inl rfl)⟩
                         else ⟨1, (as_zero_iff _).2 (Or.inr rfl)⟩
      left_inv := by
        intro x
        rcases (as_zero_iff x.val).1 x.property with hx | hx
        · simp [hx, ← Subtype.val_inj]
        · simp [hx, ← Subtype.val_inj]
      right_inv := by
        intro i
        fin_cases i <;> simp }
  rw [Nat.card_congr e, Nat.card_fin]

private theorem as_tr (x : F) : tr (asMap x) = 0 := by
  change tr (x ^ 2 + x) = 0
  rw [tr_add, tr_sq, ← two_mul]
  rw [show (2 : ZMod 2) = 0 from CharP.cast_eq_zero _ 2, zero_mul]

theorem as_range_iff (u : F) : u ∈ (asMap : F →+ F).range ↔ tr u = 0 := by
  let traceHom : F →+ ZMod 2 := (Algebra.trace (ZMod 2) F).toAddMonoidHom
  have hle : (asMap : F →+ F).range ≤ traceHom.ker := by
    rintro _ ⟨x, rfl⟩
    exact as_tr x
  have hc := AddSubgroup.card_ker_mul_card_range (asMap : F →+ F)
  have ht := AddSubgroup.card_ker_mul_card_of_surjective (f := traceHom) (tr_surj (F := F))
  rw [as_card_ker] at hc
  rw [show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]] at ht
  have heq : (asMap : F →+ F).range = traceHom.ker := by
    apply SetLike.ext'
    exact Set.eq_of_subset_of_ncard_le hle (by
      change Nat.card traceHom.ker ≤ Nat.card (asMap : F →+ F).range
      omega)
  rw [heq]
  rfl

private theorem as_fiber_card (u : F) :
    Nat.card {x : F // asMap x = u} = if tr u = 0 then 2 else 0 := by
  classical
  by_cases hu : tr u = 0
  · obtain ⟨x, rfl⟩ := (as_range_iff u).2 hu
    rw [ite_eq_left hu]
    calc
      Nat.card {y : F // asMap y = asMap x} =
          Nat.card (asMap : F →+ F).ker :=
        Nat.card_congr ((asMap : F →+ F).fiberEquivKer x)
      _ = 2 := as_card_ker
  · rw [ite_eq_right hu, Nat.card_eq_zero]
    exact Or.inl ⟨fun x => hu ((as_range_iff u).1 ⟨x.val, x.property⟩)⟩

theorem sum_as_fibers {R : Type*} [AddCommMonoid R] (g : F → R) :
    ∑ x : F, g (asMap x) =
      ∑ u : F, if tr u = 0 then g u + g u else 0 := by
  classical
  rw [← Finset.sum_fiberwise univ asMap (fun x => g (asMap x))]
  apply sum_congr rfl
  intro u _
  have hcount : (univ.filter (fun x : F => asMap x = u)).card =
      if tr u = 0 then 2 else 0 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, as_fiber_card]
  calc
    (∑ x ∈ univ.filter (fun x : F => asMap x = u), g (asMap x)) =
        ∑ x ∈ univ.filter (fun x : F => asMap x = u), g u :=
      sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2
    _ = _ := by
      rw [sum_const, hcount]
      split <;> simp [two_nsmul]

theorem sign_add (x y : F) : sign (x + y) = sign x * sign y := by
  unfold sign
  rw [tr_add]
  rcases zmod2_cases (tr x) with hx | hx <;>
    rcases zmod2_cases (tr y) with hy | hy <;> rw [hx, hy] <;> decide

theorem sign_sq (x : F) : sign (x ^ 2) = sign x := by
  unfold sign
  rw [tr_sq]

local instance : DecidableEq F := Classical.decEq F

def kloosterman (A B : F) : ℤ :=
  ∑ u : F, if u = 0 then 0 else sign (A * u + B / u)

theorem pair_reciprocals (e x : F) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    e / x + e / (x + 1) = e / asMap x := by
  have hx' : x + 1 ≠ 0 := by
    simpa [add_eq_zero_iff_eq_neg, neg_eq_self] using hx1
  change e / x + e / (x + 1) = e / (x ^ 2 + x)
  rw [show x ^ 2 + x = x * (x + 1) by ring]
  field_simp [hx, hx']
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination (x * e) * htwo

private theorem linear_term_through_as {k : F} (hk : tr k = 0) :
    ∃ A : F, ∀ x : F, tr (k * x) = tr (A * asMap x) := by
  obtain ⟨v, hv⟩ := (as_range_iff k).2 hk
  refine ⟨v ^ 2, fun x => ?_⟩
  change v ^ 2 + v = k at hv
  change tr (k * x) = tr (v ^ 2 * (x ^ 2 + x))
  rw [← hv, add_mul, mul_add, tr_add, tr_add,
    show v ^ 2 * x ^ 2 = (v * x) ^ 2 by ring, tr_sq, add_comm]

private theorem two_pole_sum_of_trace (k A e : F)
    (hA : ∀ x : F, tr (k * x) = tr (A * asMap x)) :
    (∑ x : F, if x = 0 ∨ x = 1 then 0 else sign (k * x + e / x + e / (x + 1))) =
      kloosterman A e + kloosterman (A + 1) e := by
  classical
  let g : F → ℤ := fun u => if u = 0 then 0 else sign (A * u + e / u)
  have hpoint (x : F) :
      (if x = 0 ∨ x = 1 then 0 else sign (k * x + e / x + e / (x + 1))) =
        g (asMap x) := by
    by_cases hx : x = 0 ∨ x = 1
    · simp only [ite_eq_left hx, g, ite_eq_left ((as_zero_iff x).2 hx)]
    · have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
      have hx1 : x ≠ 1 := fun h => hx (Or.inr h)
      simp only [g, ite_eq_right hx]
      rw [ite_eq_right (fun h => hx ((as_zero_iff x).1 h)),
        add_assoc, pair_reciprocals e x hx0 hx1, sign_add, sign_add]
      unfold sign
      rw [hA]
  simp_rw [hpoint]
  rw [sum_as_fibers, kloosterman, kloosterman, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h0 : u = 0
  · simp [g, h0]
  have he : sign ((A + 1) * u + e / u) = sign u * g u := by
    simp only [g, ite_eq_right h0, ← sign_add]
    congr 1
    ring
  rw [ite_eq_right h0, ite_eq_right h0, he, ← show g u = sign (A * u + e / u) by
    simp [g, h0]]
  by_cases ht : tr u = 0 <;> simp [ht, sign]

theorem two_pole_sum (k e : F) (hk : tr k = 0) :
    ∃ A : F,
      (∑ x : F, if x = 0 ∨ x = 1 then 0 else sign (k * x + e / x + e / (x + 1))) =
        kloosterman A e + kloosterman (A + 1) e := by
  obtain ⟨A, hA⟩ := linear_term_through_as hk
  exact ⟨A, two_pole_sum_of_trace k A e hA⟩


end ArcTrace

end

end TraceQuotient

section KloostermanBound

/-! Elementary characteristic-two Kloosterman estimates for the Héger–Nagy construction. -/

open Finset

namespace HegerNagy.Kloosterman

variable {F : Type*} [Field F] [CharP F 2]

local instance : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- The absolute field trace. -/
noncomputable abbrev absoluteTrace : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F

private theorem add_self_eq_zero (x : F) : x + x = 0 := by
  have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [← two_mul, h, zero_mul]

private theorem kloosterman_neg_eq_self (x : F) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_eq_zero x)

private theorem traceBit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def bitSign : AddChar (ZMod 2) ℝ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := ite_eq_left rfl
  map_add_eq_mul' x y := by
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rcases traceBit_cases x with rfl | rfl <;>
      rcases traceBit_cases y with rfl | rfl <;> simp [h]

/-- The real-valued sign `(-1)^tr(x)` of the absolute trace. -/
noncomputable def traceSign : AddChar F ℝ :=
  bitSign.compAddMonoidHom (absoluteTrace : F →ₗ[ZMod 2] ZMod 2).toAddMonoidHom

theorem traceSign_apply (x : F) :
    traceSign x = if absoluteTrace x = 0 then 1 else -1 := rfl

private theorem traceSign_sq (x : F) : traceSign x ^ 2 = 1 := by
  rw [traceSign_apply]
  split <;> norm_num

/-- The additive Artin–Schreier map in characteristic two. -/
private def artinSchreier : F →+ F where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' x y := by
    have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination x * y * h

@[simp] theorem artinSchreier_apply (x : F) : artinSchreier x = x ^ 2 + x := rfl

private theorem artinSchreier_eq_zero_iff (x : F) : artinSchreier x = 0 ↔ x = 0 ∨ x = 1 := by
  have h : artinSchreier x = x * (x + 1) := by simp [pow_two, mul_add]
  rw [h, mul_eq_zero, ← eq_neg_iff_add_eq_zero, kloosterman_neg_eq_self]

private theorem card_artinSchreier_ker : Nat.card (artinSchreier : F →+ F).ker = 2 := by
  let f : ZMod 2 → (artinSchreier : F →+ F).ker := fun b =>
    ⟨algebraMap (ZMod 2) F b, by
      change artinSchreier _ = 0
      rw [artinSchreier_eq_zero_iff]
      rcases traceBit_cases b with rfl | rfl <;> simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact (algebraMap (ZMod 2) F).injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      change artinSchreier x = 0 at hx
      rcases (artinSchreier_eq_zero_iff x).mp hx with rfl | rfl
      · exact ⟨0, Subtype.ext (map_zero _)⟩
      · exact ⟨1, Subtype.ext (map_one _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]

section FiniteTrace

variable [Finite F]

private theorem absoluteTrace_sq (x : F) : absoluteTrace (x ^ 2) = absoluteTrace x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x

private theorem absoluteTrace_artinSchreier (x : F) : absoluteTrace (artinSchreier x) = 0 := by
  rw [artinSchreier_apply, map_add, absoluteTrace_sq, add_self_eq_zero]

/-- The image of the Artin–Schreier map equals the kernel of the absolute trace. -/
private theorem artinSchreier_range :
    (artinSchreier : F →+ F).range = (absoluteTrace : F →ₗ[ZMod 2] ZMod 2).toAddMonoidHom.ker := by
  let tr := (absoluteTrace : F →ₗ[ZMod 2] ZMod 2).toAddMonoidHom
  change (artinSchreier : F →+ F).range = tr.ker
  apply AddSubgroup.eq_of_le_of_card_ge
  · intro u hu
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hu
    exact absoluteTrace_artinSchreier x
  · have h₁ := AddSubgroup.card_ker_mul_card_range (artinSchreier : F →+ F)
    rw [card_artinSchreier_ker] at h₁
    have h₂ := AddSubgroup.card_ker_mul_card_of_surjective
      (f := tr) (Algebra.trace_surjective (ZMod 2) F)
    rw [Nat.card_zmod] at h₂
    omega

/-- The fiber cardinality, expressed as the trace-sign weight used in the square identity. -/
private theorem artinSchreier_fiber_card (u : F) :
    (Nat.card {t : F // artinSchreier t = u} : ℝ) = 1 + traceSign u := by
  classical
  by_cases hu : absoluteTrace u = 0
  · have hm : u ∈ (artinSchreier : F →+ F).range := by
      rw [artinSchreier_range]
      exact hu
    obtain ⟨t, rfl⟩ := AddMonoidHom.mem_range.mp hm
    have hcard : Nat.card {x : F // artinSchreier x = artinSchreier t} = 2 := by
      rw [← card_artinSchreier_ker (F := F)]
      exact Nat.card_congr ((artinSchreier : F →+ F).fiberEquivKer t)
    rw [hcard, traceSign_apply, ite_eq_left hu]
    norm_num
  · have hEmpty : IsEmpty {t : F // artinSchreier t = u} :=
      ⟨fun ⟨t, ht⟩ => hu (ht ▸ absoluteTrace_artinSchreier t)⟩
    rw [Nat.card_of_isEmpty, traceSign_apply, ite_eq_right hu]
    norm_num

theorem traceSign_ne_one : (traceSign : AddChar F ℝ) ≠ 1 := by
  obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod 2) F 1
  apply AddChar.ne_one_iff.mpr
  refine ⟨z, ?_⟩
  change absoluteTrace z = 1 at hz
  rw [traceSign_apply, hz, ite_eq_right one_ne_zero]
  norm_num

end FiniteTrace

section Sums

variable [Fintype F]

open scoped Classical in
private theorem sum_traceSign_mul (a : F) :
    ∑ b : F, traceSign (a * b) = if a = 0 then (Fintype.card F : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [ite_eq_right ha]
    change ∑ b : F, (traceSign.mulShift a) b = 0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    apply AddChar.ne_one_iff.mpr
    obtain ⟨z, hz⟩ := AddChar.ne_one_iff.mp (traceSign_ne_one (F := F))
    refine ⟨z / a, ?_⟩
    rwa [AddChar.mulShift_apply, mul_div_cancel₀ _ ha]

open scoped Classical in
/-- The (unnormalized) Kloosterman sum over the nonzero field elements. -/
noncomputable def K (c : F) : ℝ :=
  ∑ x : Fˣ, traceSign ((x : F) + c * (x : F)⁻¹)

local notation "q" => (Fintype.card F : ℝ)

omit [CharP F 2] in
open scoped Classical in
private theorem sum_units_add_zero (f : F → ℝ) :
    (∑ x : Fˣ, f x) + f 0 = ∑ x : F, f x := by
  have hUnits : (∑ x : Fˣ, f x) = ∑ x : {x : F // x ≠ 0}, f x :=
    Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  rw [hUnits, ← Finset.sum_subtype (univ.erase 0) (by simp) f]
  exact Finset.sum_erase_add _ _ (mem_univ 0)

omit [CharP F 2] in
open scoped Classical in
private theorem card_units_real : (Fintype.card Fˣ : ℝ) = q - 1 := by
  have h := Fintype.card_eq_card_units_add_one (α := F)
  push_cast [h]
  ring

open scoped Classical in
private theorem sum_traceSign_units : ∑ x : Fˣ, traceSign (x : F) = -1 := by
  have h := sum_units_add_zero (F := F) traceSign
  rw [AddChar.map_zero_eq_one] at h
  have hsum := sum_traceSign_mul (1 : F)
  simp only [one_mul, one_ne_zero, ite_false] at hsum
  linarith

/-- The zero coefficient is the sum of a nontrivial character over the nonzero elements. -/
theorem K_zero : K (0 : F) = -1 := by
  unfold K
  simpa only [zero_mul, add_zero] using sum_traceSign_units (F := F)

private abbrev OffPair (F : Type*) [Field F] := {p : Fˣ × Fˣ // p.1 ≠ p.2}
private abbrev ArtinInput (F : Type*) [Field F] [CharP F 2] :=
  {t : F // artinSchreier t ≠ 0}

omit [Fintype F] in
private theorem units_sum_ne_zero {x y : Fˣ} (h : x ≠ y) : (x : F) + (y : F) ≠ 0 := by
  intro hz
  apply h
  apply Units.ext
  simpa only [kloosterman_neg_eq_self] using eq_neg_of_add_eq_zero_left hz

omit [Fintype F] in
private theorem artinSchreier_ne_zero_iff (t : F) :
    artinSchreier t ≠ 0 ↔ t ≠ 0 ∧ t + 1 ≠ 0 := by
  have h : artinSchreier t = t * (t + 1) := by simp [pow_two, mul_add]
  rw [h, mul_ne_zero_iff]

/-- Off-diagonal pairs are parametrized by (s=x+y) and (t=x/s). -/
private def offPairEquiv : OffPair F ≃ Fˣ × ArtinInput F where
  toFun p := by
    let x : F := p.1.1
    let y : F := p.1.2
    have hs : x + y ≠ 0 := units_sum_ne_zero p.2
    refine ⟨Units.mk0 (x + y) hs, ⟨x / (x + y), ?_⟩⟩
    rw [artinSchreier_ne_zero_iff]
    refine ⟨div_ne_zero p.1.1.ne_zero hs, ?_⟩
    have h : x / (x + y) + 1 = y / (x + y) := by
      rw [← (div_self hs : (x + y) / (x + y) = 1), ← add_div, ← add_assoc, add_self_eq_zero, zero_add]
    rw [h]
    exact div_ne_zero p.1.2.ne_zero hs
  invFun p := by
    let s : F := p.1
    let t : F := p.2
    obtain ⟨ht, ht1⟩ := (artinSchreier_ne_zero_iff t).1 p.2.2
    refine ⟨(Units.mk0 (s * t) (mul_ne_zero p.1.ne_zero ht),
      Units.mk0 (s * (t + 1)) (mul_ne_zero p.1.ne_zero ht1)), ?_⟩
    intro h
    have h' : s * t = s * (t + 1) := congrArg Units.val h
    have ht' : t = t + 1 := mul_left_cancel₀ p.1.ne_zero h'
    exact one_ne_zero (add_left_cancel (ht'.symm.trans (add_zero t).symm))
  left_inv p := by
    have hs := units_sum_ne_zero p.2
    apply Subtype.ext
    apply Prod.ext <;> apply Units.ext
    · change ((p.1.1 : F) + (p.1.2 : F)) *
        ((p.1.1 : F) / ((p.1.1 : F) + (p.1.2 : F))) = (p.1.1 : F)
      exact mul_div_cancel₀ _ hs
    · change ((p.1.1 : F) + (p.1.2 : F)) *
        ((p.1.1 : F) / ((p.1.1 : F) + (p.1.2 : F)) + 1) = (p.1.2 : F)
      rw [mul_add, mul_div_cancel₀ _ hs, mul_one, ← add_assoc, add_self_eq_zero, zero_add]
  right_inv p := by
    have hs : ((p.1 : F) * (p.2 : F) + (p.1 : F) * ((p.2 : F) + 1)) = (p.1 : F) := by
      rw [mul_add, mul_one, ← add_assoc, add_self_eq_zero, zero_add]
    apply Prod.ext
    · exact Units.ext hs
    · apply Subtype.ext
      change ((p.1 : F) * (p.2 : F)) /
        ((p.1 : F) * (p.2 : F) + (p.1 : F) * ((p.2 : F) + 1)) = (p.2 : F)
      rw [hs, mul_div_cancel_left₀ _ p.1.ne_zero]

omit [Fintype F] in
private theorem combined_exponent (c : F) (p : OffPair F) :
    let s : F := (offPairEquiv p).1
    let t : F := (offPairEquiv p).2
    ((p.1.1 : F) + c * (p.1.1 : F)⁻¹) + ((p.1.2 : F) + c * (p.1.2 : F)⁻¹) =
      s + (c / s) * (artinSchreier t)⁻¹ := by
  let x : F := p.1.1
  let y : F := p.1.2
  have hx : x ≠ 0 := p.1.1.ne_zero
  have hy : y ≠ 0 := p.1.2.ne_zero
  have hs : x + y ≠ 0 := units_sum_ne_zero p.2
  change (x + c * x⁻¹) + (y + c * y⁻¹) =
    x + y + (c / (x + y)) * (artinSchreier (x / (x + y)))⁻¹
  have hArtin : artinSchreier (x / (x + y)) = x * y / (x + y)^2 := by
    rw [artinSchreier_apply]
    field_simp
    rw [← add_assoc, add_self_eq_zero, zero_add]
  rw [hArtin]
  field_simp
  ring

open scoped Classical in
private theorem sum_artinSchreier_nonzero (f : F → ℝ) :
    (∑ t : ArtinInput F, f (artinSchreier (t : F))) =
      ∑ u : Fˣ, (1 + traceSign (u : F)) * f u := by
  let g : ArtinInput F → Fˣ := fun t => Units.mk0 (artinSchreier (t : F)) t.2
  rw [← Fintype.sum_fiberwise g]
  apply sum_congr rfl
  intro u _
  let e : {t : ArtinInput F // g t = u} ≃ {t : F // artinSchreier t = (u : F)} :=
    { toFun := fun t => ⟨t.1, congrArg Units.val t.2⟩
      invFun := fun t => ⟨⟨t, by rw [t.2]; exact u.ne_zero⟩, Units.ext t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ _t : {t : F // artinSchreier t = (u : F)}, f u := by
      apply Fintype.sum_equiv e
      intro t
      exact congrArg f (congrArg Units.val t.2)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        artinSchreier_fiber_card]

private def reciprocalPerm (c : F) (hc : c ≠ 0) : Equiv.Perm Fˣ :=
  (Equiv.inv Fˣ).trans (Equiv.mulLeft (Units.mk0 c hc))

omit [CharP F 2] [Fintype F] in
@[simp] private theorem reciprocalPerm_val (c : F) (hc : c ≠ 0) (u : Fˣ) :
    (reciprocalPerm c hc u : F) = c / (u : F) := by
  simp [reciprocalPerm, div_eq_mul_inv]

open scoped Classical in
private theorem sum_traceSign_div (c : F) (hc : c ≠ 0) :
    ∑ u : Fˣ, traceSign (c / (u : F)) = -1 := by
  rw [← sum_traceSign_units (F := F)]
  exact Fintype.sum_equiv (reciprocalPerm c hc) _ _ (by simp)

open scoped Classical in
private theorem expanded_square (c : F) :
    K c ^ 2 = q - 1 + ∑ s : Fˣ, traceSign (s : F) *
      ∑ u : Fˣ, (1 + traceSign (u : F)) * traceSign ((c / (s : F)) * (u : F)⁻¹) := by
  let term (p : Fˣ × Fˣ) : ℝ :=
    traceSign ((p.1 : F) + c * (p.1 : F)⁻¹) * traceSign ((p.2 : F) + c * (p.2 : F)⁻¹)
  have hOff : (∑ p : OffPair F, term p.1) = ∑ s : Fˣ, traceSign (s : F) *
      ∑ u : Fˣ, (1 + traceSign (u : F)) * traceSign ((c / (s : F)) * (u : F)⁻¹) := by
    let newTerm (p : Fˣ × ArtinInput F) : ℝ :=
      traceSign ((p.1 : F) + (c / (p.1 : F)) * (artinSchreier (p.2 : F))⁻¹)
    calc
      _ = ∑ p : Fˣ × ArtinInput F, newTerm p :=
        Fintype.sum_equiv offPairEquiv _ _ (fun p => by
          unfold term newTerm
          rw [← AddChar.map_add_eq_mul, combined_exponent c p])
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro s _
        simp only [newTerm, AddChar.map_add_eq_mul, ← mul_sum]
        rw [sum_artinSchreier_nonzero (fun u => traceSign ((c / (s : F)) * u⁻¹))]
  have hDiag : (∑ p : {p : Fˣ × Fˣ // ¬p.1 ≠ p.2}, term p.1) = q - 1 := by
    let e : {p : Fˣ × Fˣ // ¬p.1 ≠ p.2} ≃ Fˣ :=
      { toFun := fun p => p.1.1
        invFun := fun x => ⟨(x, x), not_not.mpr rfl⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ => by
          have hxy : x = y := not_not.mp h
          subst y
          rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑ _x : Fˣ, (1 : ℝ) := Fintype.sum_equiv e _ _ (fun ⟨⟨x, y⟩, h⟩ => by
        have hxy : x = y := not_not.mp h
        subst y
        simpa only [term, ← pow_two] using traceSign_sq ((x : F) + c * (x : F)⁻¹))
      _ = _ := by simp [card_units_real]
  rw [K, pow_two, Finset.sum_mul_sum, ← Fintype.sum_prod_type term,
    ← Fintype.sum_subtype_add_sum_subtype (fun p : Fˣ × Fˣ => p.1 ≠ p.2) term,
    hOff, hDiag, add_comm]

open scoped Classical in
/-- The square identity with the reciprocal permutation of the nonzero coefficients. -/
private theorem K_sq (c : F) (hc : c ≠ 0) :
    K c ^ 2 = q + ∑ s : Fˣ, traceSign (s : F) * K (c / (s : F)) := by
  have hInner (s : Fˣ) : ∑ u : Fˣ, (1 + traceSign (u : F)) *
      traceSign ((c / (s : F)) * (u : F)⁻¹) = -1 + K (c / (s : F)) := by
    simp only [add_mul, one_mul, sum_add_distrib, ← AddChar.map_add_eq_mul, ← div_eq_mul_inv]
    rw [sum_traceSign_div _ (div_ne_zero hc s.ne_zero)]
    simp only [K, div_eq_mul_inv]
  simp only [expanded_square, hInner, mul_add, mul_neg, mul_one, sum_add_distrib, sum_neg_distrib]
  rw [sum_traceSign_units]
  ring

/-- Orthogonality in the coefficient gives the full second moment. -/
private theorem sum_K_sq : ∑ b : F, K b ^ 2 = q * (q - 1) := by
  classical
  have hPair (b : F) (x y : Fˣ) :
      traceSign ((x : F) + b * (x : F)⁻¹) * traceSign ((y : F) + b * (y : F)⁻¹) =
        traceSign ((x : F) + (y : F)) * traceSign (((x : F)⁻¹ + (y : F)⁻¹) * b) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hCoeff (x y : Fˣ) : (x : F)⁻¹ + (y : F)⁻¹ = 0 ↔ x = y := by
    constructor
    · intro h
      apply Units.ext
      apply inv_injective
      simpa only [kloosterman_neg_eq_self] using eq_neg_of_add_eq_zero_left h
    · rintro rfl
      exact add_self_eq_zero _
  simp only [K, pow_two, Finset.sum_mul_sum, hPair]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Fˣ, ∑ y : Fˣ, traceSign ((x : F) + (y : F)) *
          (if x = y then q else 0) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, sum_traceSign_mul]
      simp only [hCoeff]
    _ = q * (q - 1) := by
      have hDiag (x : Fˣ) : ∑ y : Fˣ, traceSign ((x : F) + (y : F)) *
          (if x = y then q else 0) = q := by
        rw [Finset.sum_eq_single x]
        · simp [add_self_eq_zero]
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
      simp only [hDiag, sum_const, card_univ, nsmul_eq_mul, card_units_real]
      ring

open scoped Classical in
/-- The second moment with the zero coefficient excluded. -/
private theorem sum_units_K_sq : ∑ b : Fˣ, K (b : F) ^ 2 = q * (q - 1) - 1 := by
  have h := sum_units_add_zero (fun b : F => K b ^ 2)
  rw [sum_K_sq, K_zero] at h
  linarith

/-- Cauchy–Schwarz with the exact second moment over nonzero coefficients. -/
private theorem K_sq_le (c : F) (hc : c ≠ 0) :
    K c ^ 2 ≤ q + Real.sqrt ((q - 1) * (q * (q - 1) - 1)) := by
  classical
  have hPerm :
      (∑ s : Fˣ, K (c / (s : F)) ^ 2) = ∑ s : Fˣ, K (s : F) ^ 2 :=
    Fintype.sum_equiv (reciprocalPerm c hc) _ _ (by simp)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Fˣ)
    (fun s => traceSign (s : F)) (fun s => K (c / (s : F)))
  simp only [traceSign_sq, sum_const, card_univ, nsmul_eq_mul, mul_one, hPerm,
    sum_units_K_sq, card_units_real] at hCS
  rw [K_sq c hc]
  apply add_le_add_right
  calc
    _ ≤ |∑ s : Fˣ, traceSign (s : F) * K (c / (s : F))| := le_abs_self _
    _ ≤ _ := Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans hCS) |>.2 (by
      rwa [sq_abs])

/-- A simpler squared estimate, also valid at the zero coefficient. -/
private theorem K_sq_le_add_mul_sqrt (c : F) : K c ^ 2 ≤ q + q * Real.sqrt q := by
  have hq : 1 ≤ q := by exact_mod_cast Fintype.card_pos (α := F)
  have hq0 : 0 ≤ q := by positivity
  by_cases hc : c = 0
  · subst c
    rw [K_zero, neg_sq, one_pow]
    exact hq.trans (le_add_of_nonneg_right (by positivity))
  · refine (K_sq_le c hc).trans (add_le_add_right ?_ q)
    have hMoment : q * (q - 1) - 1 ≤ q * q := by nlinarith
    have hProduct : (q - 1) * (q * (q - 1) - 1) ≤ q * (q * q) :=
      (mul_le_mul_of_nonneg_left hMoment (sub_nonneg.mpr hq)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (mul_nonneg hq0 hq0))
    refine (Real.sqrt_le_sqrt hProduct).trans_eq ?_
    rw [← sq, Real.sqrt_mul hq0, Real.sqrt_sq hq0, mul_comm]

/-- The elementary bound for every coefficient when the field has at least 16 elements. -/
theorem abs_K_le (c : F) (hq : 16 ≤ Fintype.card F) :
    |K c| ≤ (6 / 5 : ℝ) * q ^ (3 / 4 : ℝ) := by
  have hq0 : 0 ≤ q := by positivity
  have hq16 : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt : (4 : ℝ) ≤ Real.sqrt q := by
    apply (Real.le_sqrt (by norm_num) hq0).2
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using hq16
  have hpow : (q ^ (3 / 4 : ℝ)) ^ 2 = q * Real.sqrt q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
    norm_num
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
  have hBound : K c ^ 2 ≤ ((6 / 5 : ℝ) * q ^ (3 / 4 : ℝ)) ^ 2 := by
    calc
      _ ≤ q + q * Real.sqrt q := K_sq_le_add_mul_sqrt c
      _ ≤ _ := by
        rw [mul_pow, hpow]
        nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hsqrt)]
  have hRhs : 0 ≤ (6 / 5 : ℝ) * q ^ (3 / 4 : ℝ) := by positivity
  exact (abs_le_of_sq_le_sq hBound hRhs)

end Sums

end HegerNagy.Kloosterman

end KloostermanBound
