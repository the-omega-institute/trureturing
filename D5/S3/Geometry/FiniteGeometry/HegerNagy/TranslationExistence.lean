/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Find disjoint translated norm arcs over large finite fields. -/

import D5.S3.Geometry.FiniteGeometry.HegerNagy.CharacterSums
import Mathlib.Tactic.Ring

section CertificateReduction

noncomputable section

namespace ArcTrace

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

local instance : DecidableEq F := Classical.decEq F

omit [Fintype F] in
private theorem add_self_zero (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]

def spanPair (a b : F) : Finset F := {0, a, b, a + b}

def obstruction (s h : F) : ZMod 2 := tr (h / (1 + s) ^ 2)

def IsTranslationCertificate (a b : F) : Prop :=
  (spanPair a b).card = 4 ∧
    ∀ h ∈ spanPair a b, ∀ k ∈ spanPair a b,
      1 + h + k ≠ 0 ∧ obstruction (h + k) h = 0

private theorem span_pair_card {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    (spanPair a b).card = 4 := by
  have h₁ : a + b ≠ 0 := by simpa [add_eq_zero_iff_eq_neg, neg_eq_self] using hab
  have h₂ : a + b ≠ a := by simpa using hb0
  have h₃ : a + b ≠ b := by simpa using ha0
  unfold spanPair
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simpa [eq_comm] using h₃
  · simp [hab, Ne.symm h₂]
  · simp [Ne.symm ha0, Ne.symm hb0, Ne.symm h₁]

omit [Fintype F] in
private theorem span_pair_add {a b h k : F} (hh : h ∈ spanPair a b) (hk : k ∈ spanPair a b) :
    h + k ∈ spanPair a b := by
  have h₁ : a + (a + b) = b := by rw [← add_assoc, add_self_zero, zero_add]
  have h₂ : b + (a + b) = a := by rw [add_left_comm, add_self_zero, add_zero]
  simp only [spanPair, Finset.mem_insert, Finset.mem_singleton] at hh hk ⊢
  have h₃ : (a + b) + a = b := by rw [add_comm, h₁]
  have h₄ : (a + b) + b = a := by rw [add_assoc, add_self_zero, add_zero]
  rcases hh with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  all_goals try simp only [zero_add, add_zero, add_self_zero, h₁, h₂, h₃, h₄, or_true, true_or]
  exact Or.inr (Or.inr (Or.inr (add_comm _ _)))

private theorem obstruction_add (s h k : F) :
    obstruction s (h + k) = obstruction s h + obstruction s k := by
  unfold obstruction
  rw [add_div, tr_add]

set_option linter.unusedSectionVars false in
private theorem obstruction_zero (s : F) : obstruction s 0 = 0 := by
  simp [obstruction, tr]

private theorem obstruction_self (s : F) : obstruction s s = 0 := by
  by_cases h : 1 + s = 0
  · simp [obstruction, h, tr]
  have he : s / (1 + s) ^ 2 = (1 + s)⁻¹ + ((1 + s)⁻¹) ^ 2 := by
    rw [inv_pow]
    field_simp [h]
    have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -htwo
  rw [obstruction, he, tr_add, tr_sq, ← two_mul,
    show (2 : ZMod 2) = 0 from CharP.cast_eq_zero _ 2, zero_mul]

private theorem obstruction_pair_zero {a b s : F} (ha : obstruction s a = 0)
    (hb : obstruction s b = 0) (h : F) (hh : h ∈ spanPair a b) :
    obstruction s h = 0 := by
  simp only [spanPair, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact obstruction_zero s
  · exact ha
  · exact hb
  · simp [obstruction_add, ha, hb]

private theorem certificate_of_four_traces {a b d : F}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : a ≠ b)
    (hb₁ₐ : b ≠ 1 + a) (hd : d ^ 2 = a)
    (ha : tr a = 0) (hb : tr b = 0) (hc : tr (b / (1 + a) ^ 2) = 0)
    (h₁ : tr (d / (1 + b)) = 0) (h₂ : tr (d / (1 + (a + b))) = 0) :
    IsTranslationCertificate a b := by
  have hab1 : a + b ≠ 1 := by
    intro he
    apply hb₁ₐ
    calc
      b = a + (a + b) := by rw [← add_assoc, add_self_zero, zero_add]
      _ = 1 + a := by rw [he, add_comm]
  have hnd (s : F) (hs : s ∈ spanPair a b) : 1 + s ≠ 0 := by
    simp only [spanPair, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp
    · simpa [add_comm, add_eq_zero_iff_eq_neg, neg_eq_self] using ha1
    · simpa [add_comm, add_eq_zero_iff_eq_neg, neg_eq_self] using hb1
    · simpa [add_comm, add_eq_zero_iff_eq_neg, neg_eq_self] using hab1
  have htrace (s : F) (hs : s ∈ spanPair a b) :
      obstruction s a = 0 ∧ obstruction s b = 0 := by
    simp only [spanPair, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | hs | hs | hs
    · rw [hs]
      simpa [obstruction] using And.intro ha hb
    · rw [hs]
      exact ⟨obstruction_self a, hc⟩
    · rw [hs]
      refine ⟨?_, obstruction_self b⟩
      simpa only [obstruction, div_pow, hd] using (tr_sq (d / (1 + b))).trans h₁
    · rw [hs]
      have ht : obstruction (a + b) a = 0 := by
        simpa only [obstruction, div_pow, hd] using (tr_sq (d / (1 + (a + b)))).trans h₂
      have hs := obstruction_self (a + b)
      rw [obstruction_add, ht, zero_add] at hs
      exact ⟨ht, hs⟩
  refine ⟨span_pair_card ha0 hb0 hab, fun h hh k hk => ?_⟩
  have hs := span_pair_add hh hk
  obtain ⟨ha', hb'⟩ := htrace (h + k) hs
  exact ⟨by simpa only [add_assoc] using hnd (h + k) hs, obstruction_pair_zero ha' hb' h hh⟩


end ArcTrace

end

end CertificateReduction

section LargeFieldExistence

open Finset
open HegerNagy.Kloosterman
open scoped BigOperators Classical

noncomputable section
set_option linter.unusedSectionVars false
namespace ArcTrace

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
local instance : Algebra (ZMod 2) F := ZMod.algebra F 2
local notation "χ" => (traceSign : AddChar F ℝ)
local notation "q" => (Fintype.card F : ℝ)

private theorem trace_eq (x : F) : tr x = absoluteTrace x := rfl

private theorem sign_cast (x : F) : (sign x : ℝ) = χ x := by
  rw [traceSign_apply, ← trace_eq]
  unfold sign
  split <;> norm_num

private theorem abs_sign (x : F) : |χ x| = 1 := by
  rw [traceSign_apply]
  split <;> norm_num

private theorem self_add (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]

private def S (A B : F) : ℝ := ∑ x : F, if x = 0 then 0 else χ (A*x + B/x)

private theorem sum_mask_zero (f : F → ℝ) :
    (∑ x : F, if x = 0 then 0 else f x) = ∑ x ∈ univ.erase 0, f x := by
  rw [show univ.erase (0:F) = univ.filter (fun x => x ≠ 0) by ext x; simp,
    sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private theorem S_eq_K (A B : F) (hA : A ≠ 0) : S A B = K (A*B) := by
  unfold S
  have he : K (A*B) = ∑ x : F, if x = 0 then 0 else χ (x+(A*B)*x⁻¹) := by
    unfold K
    rw [sum_mask_zero, sum_subtype (p := fun x : F => x ≠ 0) (univ.erase 0) (by simp)]
    exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  rw [he]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ A hA) _ _ ?_
  intro x
  change (if x = 0 then 0 else χ (A*x+B/x)) =
    (if A*x = 0 then 0 else χ (A*x + (A*B)*(A*x)⁻¹))
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_right (mul_ne_zero hA hx)]
    congr 1
    field_simp
private theorem S_zero (B : F) (hB : B ≠ 0) : S 0 B = -1 := by
  unfold S
  have h := Equiv.sum_comp (Equiv.inv F) (fun x : F => if x = 0 then (0 : ℝ) else χ (B*x))
  have he : S B 0 = -1 := by rw [S_eq_K B 0 hB, mul_zero, K_zero]
  rw [← he]
  unfold S
  simp only [zero_div, add_zero]
  rw [← h]
  apply sum_congr rfl
  intro x _
  simp [div_eq_mul_inv]

private theorem K_linear_bound (h : 65536 ≤ Fintype.card F) (c : F) :
    |K c| ≤ 3*q/40 := by
  have hq : (65536 : ℝ) ≤ q := by exact_mod_cast h
  have hp : (16 : ℝ) ≤ q ^ (1/4 : ℝ) := by
    have hm := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 65536) hq
      (by norm_num : (0 : ℝ) ≤ 1/4)
    have he : (65536 : ℝ) ^ (1/4 : ℝ) = 16 := by
      rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
      norm_num
    rwa [he] at hm
  have hm : q = q ^ (3/4 : ℝ) * q ^ (1/4 : ℝ) := by
    rw [← Real.rpow_add (by positivity : 0 < q)]
    norm_num
  have hK := abs_K_le c (by omega : 16 ≤ Fintype.card F)
  nlinarith [mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by positivity : 0 ≤ q) (3/4 : ℝ))]

private theorem S_bound (h : 65536 ≤ Fintype.card F) (A B : F) (hB : B ≠ 0) :
    |S A B| ≤ 3*q/40 := by
  by_cases hA : A = 0
  · subst A
    rw [S_zero B hB]
    have hq : (65536 : ℝ) ≤ q := by exact_mod_cast h
    norm_num
    linarith
  · rw [S_eq_K A B hA]
    exact K_linear_bound h _

private def D : Finset F := (univ.erase 0).erase 1

private def P (k B C : F) : ℝ := ∑ x ∈ D, χ (k*x + B/x + C/(x+1))

private theorem mem_D (x : F) : x ∈ (D : Finset F) ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [D, and_comm]

private theorem P_as_mask (k B C : F) :
    P k B C = ∑ x : F, if x = 0 ∨ x = 1 then 0 else χ (k*x+B/x+C/(x+1)) := by
  unfold P
  rw [show (D : Finset F) = univ.filter (fun x => ¬ (x = 0 ∨ x = 1)) by
    ext x; simp [mem_D, not_or], sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = 0 ∨ x = 1 <;> simp [hx]

private theorem P_zero : P (0 : F) 0 0 = q - 2 := by
  have hc : (D : Finset F).card = Fintype.card F - 2 := by
    unfold D
    rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hc' : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  simp [P, hc, Nat.cast_sub hc']

private theorem P_single (k B : F) : P k B 0 = S k B - χ (k+B) := by
  unfold P S D
  have he := sum_erase_add (univ.erase (0:F)) (fun x => χ (k*x+B/x)) (a := (1:F)) (by simp)
  have hf := sum_mask_zero (fun x : F => χ (k*x+B/x))
  simp only [zero_div, add_zero] 
  rw [hf]
  simp only [mul_one, div_one] at he
  linarith

private theorem P_swap (k B : F) : P k 0 B = χ k * P k B 0 := by
  rw [P_as_mask, P_as_mask, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1:F)) _ _ ?_
  intro x
  change (if x = 0 ∨ x = 1 then 0 else χ (k*x+0/x+B/(x+1))) =
    χ k * (if x+1 = 0 ∨ x+1 = 1 then 0 else χ (k*(x+1)+B/(x+1)+0/(x+1+1)))
  have hx : x+1 = 0 ↔ x = 1 := by simp [add_eq_zero_iff_eq_neg, neg_eq_self]
  have hx' : x+1 = 1 ↔ x = 0 := by simp
  simp only [hx, hx', zero_div, add_zero]
  by_cases hh : x = 0 ∨ x = 1
  · simp [hh, or_comm]
  · have hh' : ¬ (x = 1 ∨ x = 0) := fun h => hh h.symm
    simp only [ite_eq_right hh, ite_eq_right hh']
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [mul_add, mul_one]
    calc
      k*x+B/(x+1) = k*x+B/(x+1)+0 := by ring
      _ = k+(k*x+k+B/(x+1)) := by have hh := self_add k; linear_combination -hh

private theorem P_linear_bound (k : F) (hk : k ≠ 0) : |P k 0 0| ≤ 2 := by
  rw [P_single, S_eq_K k 0 hk, mul_zero, K_zero, add_zero]
  calc
    _ ≤ |(-1:ℝ)| + |χ k| := abs_sub _ _
    _ = 2 := by rw [abs_sign]; norm_num

private theorem P_single_bound (h : 65536 ≤ Fintype.card F) (k B : F) (hB : B ≠ 0) :
    |P k B 0| ≤ if k = 0 then 2 else 3*q/40 + 1 := by
  rw [P_single]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, S_zero B hB]
    calc
      _ ≤ |(-1:ℝ)| + |χ (0+B)| := abs_sub _ _
      _ = 2 := by rw [abs_sign]; norm_num
  · rw [ite_eq_right hk]
    exact (abs_sub _ _).trans (add_le_add (S_bound h k B hB) (le_of_eq (abs_sign _)))

private theorem P_single_bound' (h : 65536 ≤ Fintype.card F) (k B : F) (hB : B ≠ 0) :
    |P k 0 B| ≤ if k = 0 then 2 else 3*q/40 + 1 := by
  rw [P_swap, abs_mul, abs_sign, one_mul]
  exact P_single_bound h k B hB

private theorem P_double (k B : F) (hk : tr k = 0) :
    ∃ A : F, P k B B = S A B + S (A+1) B := by
  obtain ⟨A,hA⟩ := two_pole_sum k B hk
  refine ⟨A, ?_⟩
  rw [P_as_mask]
  unfold kloosterman at hA
  unfold S
  have he := congrArg (fun n : ℤ => (n : ℝ)) hA
  push_cast at he
  simpa only [Int.cast_ite, Int.cast_zero, sign_cast] using he

private theorem P_double_zero (B : F) : P 0 B B = S 0 B + S 1 B := by
  rw [P_as_mask]
  let g : F → ℝ := fun u => if u = 0 then 0 else χ (B/u)
  have hp (x : F) :
      (if x = 0 ∨ x = 1 then (0:ℝ) else χ (0*x+B/x+B/(x+1))) = g (asMap x) := by
    by_cases hx : x = 0 ∨ x = 1
    · simp [hx, g, (as_zero_iff x).2 hx]
    · simp only [ite_eq_right hx, zero_mul, zero_add, g, ite_eq_right (fun he => hx ((as_zero_iff x).1 he))]
      rw [pair_reciprocals B x (fun he => hx (Or.inl he)) (fun he => hx (Or.inr he))]
  simp_rw [hp]
  rw [sum_as_fibers]
  unfold S
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · simp [hx,g]
  by_cases ht : tr x = 0
  · simp [g,hx,ht,AddChar.map_add_eq_mul,traceSign_apply,← trace_eq]
  · simp [hx,ht,AddChar.map_add_eq_mul,traceSign_apply,← trace_eq]

private theorem P_double_bound (h : 65536 ≤ Fintype.card F) (k B : F)
    (hk : tr k = 0) (hB : B ≠ 0) :
    |P k B B| ≤ if k = 0 then 3*q/40+1 else 2*(3*q/40) := by
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0, hk0, P_double_zero, S_zero B hB]
    have hb := S_bound h (1:F) B hB
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  · rw [ite_eq_right hk0]
    obtain ⟨A,hA⟩ := P_double k B hk
    rw [hA]
    exact (abs_add_le _ _).trans (by linarith [S_bound h A B hB, S_bound h (A+1) B hB])

private def Q (a l B C : F) : ℝ := ∑ x ∈ D, χ (l*(a*x+1)+B/x+C/(x+1))

private theorem Q_eq (a l B C : F) : Q a l B C = χ l * P (l*a) B C := by
  unfold Q P
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem abs_Q (a l B C : F) : |Q a l B C| = |P (l*a) B C| := by
  rw [Q_eq, abs_mul, abs_sign, one_mul]

private def I (z : F) : ℝ := if tr z = 0 then 1 else 0

private theorem indicator (z : F) : 2 * I z = 1 + χ z := by
  rw [traceSign_apply, ← trace_eq]
  unfold I
  split <;> norm_num

private def good (a c e : F) (x : F) : Prop :=
  tr (a*x+1) = 0 ∧ tr (c*(a*x+1)) = 0 ∧ tr (e/x) = 0 ∧ tr (e/(x+1)) = 0

private def M (a c e : F) : Finset F := D.filter (good a c e)

private theorem indicator_expansion (a c e : F) :
    16 * ((M a c e).card : ℝ) =
      Q a 0 0 0 + Q a 1 0 0 + Q a c 0 0 + Q a (1+c) 0 0 +
      Q a 0 e 0 + Q a 1 e 0 + Q a c e 0 + Q a (1+c) e 0 +
      Q a 0 0 e + Q a 1 0 e + Q a c 0 e + Q a (1+c) 0 e +
      Q a 0 e e + Q a 1 e e + Q a c e e + Q a (1+c) e e := by
  have hc : ((M a c e).card : ℝ) = ∑ x ∈ D, (if good a c e x then 1 else 0) := by
    unfold M
    rw [← sum_filter]
    simp
  rw [hc, mul_sum]
  unfold Q
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hi : (if good a c e x then (1:ℝ) else 0) =
      I (a*x+1) * I (c*(a*x+1)) * I (e/x) * I (e/(x+1)) := by
    unfold good I
    split_ifs <;> simp_all
  rw [hi]
  calc
    _ = (2*I (a*x+1))*(2*I (c*(a*x+1)))*(2*I (e/x))*(2*I (e/(x+1))) := by ring
    _ = _ := by
      simp only [indicator, add_mul, one_mul, zero_mul, zero_div, zero_add, add_zero,
        AddChar.map_add_eq_mul, AddChar.map_zero_eq_one]
      ring

private theorem count_bound (h : 65536 ≤ Fintype.card F)
    (a c e : F) (ha : a ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (he : e ≠ 0) (ht : tr a = 0) (htc : tr (c*a) = 0) :
    q/40 - 19 ≤ 16 * ((M a c e).card : ℝ) := by
  have h1c : 1+c ≠ 0 := by intro hh; apply hc1; exact (show (1:F) = _ from by simpa [add_eq_zero_iff_eq_neg, neg_eq_self] using hh).symm
  have hta : tr ((1+c)*a) = 0 := by rw [add_mul, one_mul, tr_add, ht, htc, add_zero]
  have hq0 : Q a 0 0 0 = q-2 := by rw [Q_eq, zero_mul, P_zero, AddChar.map_zero_eq_one, one_mul]
  have linear (l : F) (hl : l ≠ 0) : -2 ≤ Q a l 0 0 := by
    have h := P_linear_bound (l*a) (mul_ne_zero hl ha)
    rw [← abs_Q] at h
    exact (abs_le.mp h).1
  have single (l : F) : -(if l = 0 then 2 else 3*q/40+1) ≤ Q a l e 0 := by
    have h' := P_single_bound h (l*a) e he
    rw [← abs_Q] at h'
    simpa [mul_eq_zero,ha] using (abs_le.mp h').1
  have single' (l : F) : -(if l = 0 then 2 else 3*q/40+1) ≤ Q a l 0 e := by
    have h' := P_single_bound' h (l*a) e he
    rw [← abs_Q] at h'
    simpa [mul_eq_zero,ha] using (abs_le.mp h').1
  have double (l : F) (hl : tr (l*a) = 0) :
      -(if l = 0 then 3*q/40+1 else 2*(3*q/40)) ≤ Q a l e e := by
    have h' := P_double_bound h (l*a) e hl he
    rw [← abs_Q] at h'
    simpa [mul_eq_zero,ha] using (abs_le.mp h').1
  have hdouble0 := double 0 (by simp [tr])
  have hdouble1 := double 1 (by simpa using ht)
  have hdoublec := double c htc
  have hdouble1c := double (1+c) hta
  have hsingle0 := single 0
  have hsingle1 := single 1
  have hsinglec := single c
  have hsingle1c := single (1+c)
  have hsingle'0 := single' 0
  have hsingle'1 := single' 1
  have hsingle'c := single' c
  have hsingle'1c := single' (1+c)
  simp only [eq_self, ite_true, one_ne_zero, hc, h1c, ite_false] at hdouble0 hdouble1 hdoublec hdouble1c hsingle0 hsingle1 hsinglec hsingle1c hsingle'0 hsingle'1 hsingle'c hsingle'1c
  rw [indicator_expansion, hq0]
  linarith [linear 1 one_ne_zero, linear c hc, linear (1+c) h1c]

private theorem exists_a (h : 65536 ≤ Fintype.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧ tr a = 0 := by
  by_contra! hn
  have hsum := sum_as_fibers (F := F) (fun _ => (1:ℕ))
  have hsub : (univ.filter (fun x : F => tr x = 0)) ⊆ ({0,1} : Finset F) := by
    intro x hx
    have ht := (mem_filter.mp hx).2
    by_cases h0 : x = 0
    · simp [h0]
    · have h1 : x = 1 := by by_contra h1; exact hn x h0 h1 ht
      simp [h1]
  have hc := card_le_card hsub
  rw [card_pair zero_ne_one] at hc
  have hcard : Fintype.card F = (univ.filter (fun x : F => tr x = 0)).card * 2 := by
    calc
      _ = ∑ _x : F, (1:ℕ) := by simp
      _ = ∑ u : F, if tr u = 0 then (2:ℕ) else 0 := hsum
      _ = _ := by rw [← sum_filter, sum_const]; simp
  omega

private theorem exists_sqrt (a : F) : ∃ d : F, d^2 = a := by
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  obtain ⟨d, hd⟩ := e.surjective a
  refine ⟨d, ?_⟩
  change d ^ Fintype.card (ZMod 2) = a at hd
  simpa [ZMod.card] using hd

private theorem admissible_x (h : 65536 ≤ Fintype.card F)
    (a c e : F) (ha : a ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (he : e ≠ 0) (ht : tr a = 0) (htc : tr (c*a) = 0) :
    ∃ x : F, x ∈ D ∧ good a c e x ∧ a*x+1 ≠ 0 ∧ a*x+1 ≠ a := by
  have hq : (65536 : ℝ) ≤ q := by exact_mod_cast h
  have hcount := count_bound h a c e ha hc hc1 he ht htc
  have hM : 2 < (M a c e).card := by
    by_contra! hh
    have hh' : ((M a c e).card : ℝ) ≤ 2 := by exact_mod_cast hh
    linarith
  by_contra! hn
  have hsub : M a c e ⊆ ({a⁻¹, (a+1)/a} : Finset F) := by
    intro x hx
    have hh := mem_filter.mp hx
    have ho := hn x hh.1 hh.2
    by_cases hz : a*x+1 = 0
    · have hz' : a*x = 1 := by
        simpa [add_eq_zero_iff_eq_neg, neg_eq_self] using hz
      have hx' : x = a⁻¹ := by
        apply (mul_left_cancel₀ ha)
        rw [hz', mul_inv_cancel₀ ha]
      simp [hx']
    · have hh' : a*x+1 = a := ho hz
      have hx' : x = (a+1)/a := by
        apply (mul_left_cancel₀ ha)
        calc
          a*x = (a*x+1)+1 := by rw [add_assoc, self_add, add_zero]
          _ = a+1 := by rw [hh']
          _ = a*((a+1)/a) := by rw [mul_comm a, div_mul_cancel₀ _ ha]
      simp [hx']
  have hle := card_le_card hsub
  have hp : ({a⁻¹,(a+1)/a} : Finset F).card ≤ 2 := by
    by_cases heq : a⁻¹ = (a+1)/a
    · simp [heq]
    · rw [card_pair heq]
  omega

/-- Every characteristic-two finite field of order at least 65536 admits
a common two-dimensional translation certificate. -/
theorem exists_translation_certificate_large (h : 65536 ≤ Fintype.card F) :
    ∃ a b : F, IsTranslationCertificate a b := by
  obtain ⟨a,ha,ha1,hta⟩ := exists_a (F := F) h
  obtain ⟨d,hd⟩ := exists_sqrt a
  have hd0 : d ≠ 0 := by intro hh; apply ha; simpa [hh] using hd.symm
  have hap : 1+a ≠ 0 := by intro hh; apply ha1; exact (show (1:F) = _ from by simpa [add_eq_zero_iff_eq_neg, neg_eq_self] using hh).symm
  let c : F := ((1+a)^2)⁻¹
  let e : F := d/a
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hap)
  have hc1 : c ≠ 1 := by
    intro hh
    have hh' : (1+a)^2 = 1 := by
      have h' := congrArg Inv.inv hh
      simpa [c] using h'
    have htwo : (2:F) = 0 := CharP.cast_eq_zero F 2
    rw [add_sq, htwo] at hh'
    simp at hh'
    exact ha hh'
  have he : e ≠ 0 := div_ne_zero hd0 ha
  have htc : tr (c*a) = 0 := by
    have heq : c*a = (1+a)⁻¹ + ((1+a)⁻¹)^2 := by
      dsimp [c]
      rw [inv_pow]
      field_simp [hap]
      have htwo : (2:F) = 0 := CharP.cast_eq_zero F 2
      linear_combination -htwo
    rw [heq, tr_add, tr_sq, ← two_mul, show (2:ZMod 2) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
  obtain ⟨x,hx,hgood,hb0,hba⟩ := admissible_x h a c e ha hc hc1 he hta htc
  obtain ⟨hx0,hx1⟩ := (mem_D x).mp hx
  let b : F := a*x+1
  have hb1 : b ≠ 1 := by
    intro hh
    have hax : a*x = 0 := by simpa [b] using hh
    exact (mul_ne_zero ha hx0) hax
  have hb1a : b ≠ 1+a := by
    intro hh
    have hax : a*x = a := by simpa [b,add_comm (1:F) a] using hh
    exact hx1 (mul_left_cancel₀ ha (hax.trans (mul_one a).symm))
  have hbden : 1+b = a*x := by
    dsimp [b]
    rw [add_left_comm, self_add, add_zero]
  have habden : 1+(a+b) = a*(x+1) := by
    dsimp [b]
    rw [mul_add, mul_one]
    have hh := self_add (1:F)
    linear_combination hh
  obtain ⟨hb,hcb,hp,hp'⟩ := hgood
  refine ⟨a,b,certificate_of_four_traces ha ha1 hb0 hb1 (Ne.symm hba) hb1a hd hta hb ?_ ?_ ?_⟩
  · simpa [b,c,div_eq_mul_inv,mul_comm] using hcb
  · rw [hbden]
    simpa [e,div_div,mul_comm] using hp
  · rw [habden]
    simpa [e,div_div,mul_comm] using hp'


end ArcTrace

end

end LargeFieldExistence
