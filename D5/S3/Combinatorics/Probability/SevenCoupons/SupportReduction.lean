/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/SupportReduction
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Variations of a support-minimal maximizing three-draw law. -/

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Support reduction for three independent triple draws on seven coupons.
The objective uses ordered draws, so its normalization is the probability itself.
See Zderzhikov–Shabanov, arXiv:2611.38970v1, §8, with `(a,b,k) = (7,4,3)`.
-/

open scoped BigOperators
open Finset

namespace ZderzhikovSupport

set_option linter.deprecated false

section Cubic

variable {ι : Type*} [Fintype ι]

/-- The two adjacent swaps generate the symmetries used in the cubic expansion. -/
private structure Symmetric (K : ι → ι → ι → ℝ) : Prop where
  swap₁ (i j k : ι) : K i j k = K j i k
  swap₂ (i j k : ι) : K i j k = K i k j

private def form (K : ι → ι → ι → ℝ) (x y z : ι → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * ∑ k, z k * K i j k

private theorem form_swap₁ {K : ι → ι → ι → ℝ} (h : Symmetric K) (x y z : ι → ℝ) :
    form K x y z = form K y x z := by
  unfold form
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp_rw [h.swap₁ i j, mul_left_comm (x i) (y j)]

private theorem form_swap₂ {K : ι → ι → ι → ℝ} (h : Symmetric K) (x y z : ι → ℝ) :
    form K x y z = form K x z y := by
  unfold form
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  simp_rw [h.swap₂ i j, mul_left_comm (y j) (z k)]

private theorem form_add₁ (K : ι → ι → ι → ℝ) (x y u v : ι → ℝ) :
    form K (x + y) u v = form K x u v + form K y u v := by
  simp [form, add_mul, sum_add_distrib]

private theorem form_smul₁ (K : ι → ι → ι → ℝ) (t : ℝ) (x y z : ι → ℝ) :
    form K (t • x) y z = t * form K x y z := by
  simp [form, mul_assoc, mul_sum]

private theorem form_expand {K : ι → ι → ι → ℝ} (h : Symmetric K)
    (x d : ι → ℝ) (t : ℝ) :
    form K (x + t • d) (x + t • d) (x + t • d) =
      form K x x x + 3 * t * form K d x x + 3 * t^2 * form K d d x +
        t^3 * form K d d d := by
  have add₂ (a b c e : ι → ℝ) :
      form K a (b + c) e = form K a b e + form K a c e := by
    rw [form_swap₁ h a, form_add₁, form_swap₁ h b, form_swap₁ h c]
  have add₃ (a b c e : ι → ℝ) :
      form K a b (c + e) = form K a b c + form K a b e := by
    rw [form_swap₂ h a, add₂, form_swap₂ h a c, form_swap₂ h a e]
  have smul₂ (a b c : ι → ℝ) :
      form K a (t • b) c = t * form K a b c := by
    rw [form_swap₁ h a, form_smul₁, form_swap₁ h b]
  have smul₃ (a b c : ι → ℝ) :
      form K a b (t • c) = t * form K a b c := by
    rw [form_swap₂ h a, smul₂, form_swap₂ h a c]
  simp only [form_add₁, add₂, add₃, form_smul₁, smul₂, smul₃]
  rw [form_swap₂ h x x d, form_swap₁ h x d x, form_swap₁ h x d d, form_swap₂ h d x d]
  ring

variable (x : ι → ℝ)

/-- Indices of strictly positive coordinates. -/
noncomputable def support : Finset ι := univ.filter fun i => 0 < x i

@[simp] theorem mem_support {i : ι} : i ∈ support x ↔ 0 < x i := by
  simp [support]

private theorem perturb_mem {x d : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hd : ∑ i, d i = 0) (h : ∀ i, d i ≠ 0 → 0 < x i) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| ≤ ε → x + t • d ∈ stdSimplex ℝ ι := by
  let s : Finset ι := univ.filter fun i => d i ≠ 0
  have hp (i : ι) (hi : i ∈ s) : 0 < x i / |d i| :=
    div_pos (h i (mem_filter.mp hi).2) (abs_pos.mpr (mem_filter.mp hi).2)
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ x i / |d i| := by
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun i => x i / |d i|) hs
      exact ⟨_, hp i hi, hmin⟩
    · exact ⟨1, zero_lt_one, fun i hi => (hs ⟨i, hi⟩).elim⟩
  obtain ⟨ε, hε, hbound⟩ := hε
  refine ⟨ε, hε, fun t ht => ⟨?_, ?_⟩⟩
  · intro i
    change 0 ≤ x i + t * d i
    by_cases hdi : d i = 0
    · simpa [hdi] using hx.1 i
    have htd : |t * d i| ≤ x i := by
      rw [abs_mul]
      exact (le_div_iff₀ (abs_pos.mpr hdi)).mp
        (ht.trans (hbound i (by simp [s, hdi])))
    linarith [neg_abs_le (t * d i)]
  · simpa [sum_add_distrib, ← mul_sum, hd] using hx.2

private theorem quadratic_nonpos {K : ι → ι → ι → ℝ} (hK : Symmetric K)
    {x d : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hmax : ∀ y ∈ stdSimplex ℝ ι, form K y y y ≤ form K x x x)
    (hd : ∑ i, d i = 0) (hs : ∀ i, d i ≠ 0 → 0 < x i) :
    form K d d x ≤ 0 := by
  obtain ⟨ε, hε, hpert⟩ := perturb_mem hx hd hs
  have hp := hmax _ (hpert ε (by simp [abs_of_pos hε]))
  have hm := hmax _ (hpert (-ε) (by simp [abs_of_pos hε]))
  rw [form_expand hK] at hp hm
  by_contra! hn
  have hc : 0 < ε ^ 2 * form K d d x := mul_pos (pow_pos hε _) hn
  linarith

private theorem linear_zero {K : ι → ι → ι → ℝ} (hK : Symmetric K)
    {x d : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hmax : ∀ y ∈ stdSimplex ℝ ι, form K y y y ≤ form K x x x)
    (hd : ∑ i, d i = 0) (hs : ∀ i, d i ≠ 0 → 0 < x i) :
    form K d x x = 0 := by
  obtain ⟨ε, hε, hpert⟩ := perturb_mem hx hd hs
  let f : ℝ → ℝ := fun t => form K x x x + 3 * t * form K d x x +
    3 * t^2 * form K d d x + t^3 * form K d d d
  have hf : IsLocalMax f 0 := by
    apply Filter.Eventually.mono
      (Metric.ball_mem_nhds (0 : ℝ) hε)
    intro t ht
    have ht' : |t| ≤ ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht.le
    have hm := hmax _ (hpert t ht')
    rw [form_expand hK] at hm
    simpa [f] using hm
  have hdf : HasDerivAt f (3 * form K d x x) 0 := by
    unfold f
    have h₀ := hasDerivAt_const (0 : ℝ) (form K x x x)
    have h₁ := ((hasDerivAt_id' (0 : ℝ)).const_mul 3).mul_const (form K d x x)
    have h₂ := (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 3).mul_const (form K d d x)
    have h₃ := ((hasDerivAt_id' (0 : ℝ)).pow 3).mul_const (form K d d d)
    convert (((h₀.add h₁).add h₂).add h₃) using 1
    norm_num
  have := hf.hasDerivAt_eq_zero hdf
  linarith

end Cubic

/-- A draw is an unordered three-element subset of the seven coupons. -/
abbrev Triple := { A : Finset (Fin 7) // A.card = 3 }

/-- Three draws collectively cover all seven coupons. -/
def Covers (A B C : Triple) : Prop := A.val ∪ B.val ∪ C.val = univ
  deriving Decidable

/-- The ordered covering probability of three independent draws. -/
noncomputable def probability (x : Triple → ℝ) : ℝ :=
  ∑ A, ∑ B, ∑ C, if Covers A B C then x A * x B * x C else 0

/-- Every pair of distinct supported draws participates in a covering triple. -/
def PairCompletion (S : Finset Triple) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃ C ∈ S, Covers A B C

/-- The two coupons can be appended to either pair, yielding four supported draws. -/
def Rectangle (S : Finset Triple) : Prop :=
  ∃ (p q : Fin 7) (D E : Finset (Fin 7)),
    p ≠ q ∧ D ≠ E ∧ D.card = 2 ∧ E.card = 2 ∧
    p ∉ D ∧ q ∉ D ∧ p ∉ E ∧ q ∉ E ∧
    ∃ A B C F : Triple,
      A.val = insert p D ∧ B.val = insert q D ∧
      C.val = insert p E ∧ F.val = insert q E ∧
      A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ F ∈ S

private noncomputable def indicator (A B C : Triple) : ℝ := if Covers A B C then 1 else 0

private theorem indicator_symm : Symmetric indicator := by
  constructor
  · intro i j k
    simp [indicator, Covers, union_comm i.val j.val]
  · intro i j k
    simp [indicator, Covers, union_assoc, union_comm j.val k.val]

private theorem covers_ne {A B C : Triple} (h : Covers A B C) : A ≠ B := by
  rintro rfl
  have hc : (A.val ∪ C.val).card ≤ 6 := by
    simpa [A.property, C.property] using card_union_le A.val C.val
  have hu : A.val ∪ C.val = univ := by simpa [Covers] using h
  rw [hu] at hc
  simp at hc

private theorem indicator_repeat (A C : Triple) : indicator A A C = 0 := by
  exact if_neg (fun h => covers_ne h rfl)

private theorem probability_eq_form (x : Triple → ℝ) :
    probability x = form indicator x x x := by
  simp only [probability, form, mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro C _
  by_cases h : Covers A B C
  · simp [indicator, h]
    ring
  · simp [indicator, h]

private theorem continuous_probability : Continuous probability := by
  unfold probability
  apply continuous_finset_sum _ fun A _ => ?_
  apply continuous_finset_sum _ fun B _ => ?_
  apply continuous_finset_sum _ fun C _ => ?_
  split
  · exact ((continuous_apply A).mul (continuous_apply B)).mul (continuous_apply C)
  · exact continuous_const

set_option maxHeartbeats 1200000 in
/-- A global maximizer minimizing the number of positive coordinates among maximizers. -/
theorem exists_support_minimal_maximizer :
    ∃ x ∈ stdSimplex ℝ Triple,
      (∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x) ∧
      ∀ y ∈ stdSimplex ℝ Triple, probability y = probability x →
        (support x).card ≤ (support y).card := by
  let A : Triple := ⟨{0, 1, 2}, by decide⟩
  have hn : (stdSimplex ℝ Triple).Nonempty := ⟨_, single_mem_stdSimplex ℝ A⟩
  obtain ⟨x, hx, hm⟩ :=
    (isCompact_stdSimplex ℝ Triple).exists_isMaxOn hn continuous_probability.continuousOn
  classical
  let P : ℕ → Prop := fun n =>
    ∃ y ∈ stdSimplex ℝ Triple, probability y = probability x ∧ (support y).card = n
  have hp : ∃ n, P n := ⟨_, x, hx, rfl, rfl⟩
  obtain ⟨y, hy, heq, hn⟩ := Nat.find_spec hp
  refine ⟨y, hy, fun z hz => heq ▸ hm hz, fun z hz hzval => ?_⟩
  rw [hn]
  exact Nat.find_min' hp ⟨z, hz, hzval.trans heq, rfl⟩

noncomputable def exchange (A B : Triple) : Triple → ℝ :=
  Pi.single A 1 - Pi.single B 1

private theorem sum_exchange (A B : Triple) : ∑ i, exchange A B i = 0 := by
  simp [exchange, sum_sub_distrib]

private theorem exchange_supported {x : Triple → ℝ} {A B : Triple}
    (hA : A ∈ support x) (hB : B ∈ support x) :
    ∀ i, exchange A B i ≠ 0 → 0 < x i := by
  intro i hi
  by_cases hiA : i = A
  · exact (mem_support x).mp (hiA ▸ hA)
  by_cases hiB : i = B
  · exact (mem_support x).mp (hiB ▸ hB)
  exact (hi (by simp [exchange, Pi.single_eq_of_ne hiA, Pi.single_eq_of_ne hiB])).elim

private noncomputable def link (z : Triple → ℝ) (A B : Triple) :=
  ∑ T, z T * indicator A B T

private theorem link_comm (z : Triple → ℝ) (A B : Triple) : link z A B = link z B A := by
  simp [link, indicator_symm.swap₁ A B]

private theorem link_self (z : Triple → ℝ) (A : Triple) : link z A A = 0 := by
  simp [link, indicator_repeat]

private theorem form_exchange_exchange (z : Triple → ℝ) (A B C F : Triple) :
    form indicator (exchange A B) (exchange C F) z =
      link z A C - link z A F - link z B C + link z B F := by
  have eval (a : Triple) (f : Triple → ℝ) :
      (∑ i, (Pi.single a 1 : Triple → ℝ) i * f i) = f a := by
    rw [sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp only [form, exchange, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub, eval, link]
  ring

private theorem form_exchange_self (z : Triple → ℝ) (A B : Triple) :
    form indicator (exchange A B) (exchange A B) z = -2 * link z A B := by
  rw [form_exchange_exchange, link_self, link_self, link_comm z B A]
  ring

private theorem link_zero_of_no_completion {x z : Triple → ℝ} {A B : Triple}
    (hz : ∀ T, z T ≠ 0 → T ∈ support x)
    (h : ¬ ∃ C ∈ support x, Covers A B C) :
    link z A B = 0 := by
  apply sum_eq_zero
  intro T _
  by_cases ht : z T = 0
  · simp [ht]
  · have hc : ¬ Covers A B T := fun hc => h ⟨T, hz T ht, hc⟩
    simp [indicator, hc]

/-- With no supported completion, the transfer of mass between the two draws is affine.
At a maximizer it is constant, so a support-minimal maximizer has pair completion. -/
theorem pairCompletion_of_minimal {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    (hmin : ∀ y ∈ stdSimplex ℝ Triple, probability y = probability x →
      (support x).card ≤ (support y).card) :
    PairCompletion (support x) := by
  intro A hA B hB hAB
  by_contra h
  let d := exchange A B
  have hs := exchange_supported hA hB
  have hm' : ∀ y ∈ stdSimplex ℝ Triple, form indicator y y y ≤ form indicator x x x := by
    simpa only [probability_eq_form] using hm
  have hlin : form indicator d x x = 0 :=
    linear_zero indicator_symm hx hm' (sum_exchange A B) hs
  have hquad : form indicator d d x = 0 := by
    rw [form_exchange_self]
    rw [link_zero_of_no_completion (x := x) (fun T hT =>
      (mem_support x).mpr (lt_of_le_of_ne (hx.1 T) (Ne.symm hT))) h, mul_zero]
  have hcub : form indicator d d d = 0 := by
    rw [form_exchange_self]
    rw [link_zero_of_no_completion (x := x) (fun T hT => (mem_support x).mpr (hs T hT)) h, mul_zero]
  let y := x + x B • d
  have hval : probability y = probability x := by
    simp [probability_eq_form, y, form_expand indicator_symm, hlin, hquad, hcub]
  have hyA : y A = x A + x B := by simp [y, d, exchange, Pi.single_eq_of_ne hAB]
  have hyB : y B = 0 := by simp [y, d, exchange, Pi.single_eq_of_ne hAB.symm]
  have hyother (i : Triple) (hiA : i ≠ A) (hiB : i ≠ B) : y i = x i := by
    simp [y, d, exchange, Pi.single_eq_of_ne hiA, Pi.single_eq_of_ne hiB]
  have hy : y ∈ stdSimplex ℝ Triple := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hiA : i = A
      · rw [hiA, hyA]
        exact add_nonneg (hx.1 A) (hx.1 B)
      by_cases hiB : i = B
      · simp [hiB, hyB]
      · rw [hyother i hiA hiB]
        exact hx.1 i
    · simp [y, sum_add_distrib, ← mul_sum, d, sum_exchange, hx.2]
  have hsub : support y ⊆ (support x).erase B := by
    intro i hi
    by_cases hiB : i = B
    · simp [hiB, hyB] at hi
    refine mem_erase.mpr ⟨hiB, ?_⟩
    by_cases hiA : i = A
    · exact hiA ▸ hA
    · simpa [hyother i hiA hiB] using hi
  have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hB)
  exact (not_lt_of_ge (hmin y hy hval)) hlt

private theorem covers_iff_outside (A B T : Triple) :
    Covers A B T ↔ univ \ (A.val ∪ B.val) ⊆ T.val := by
  constructor
  · intro h i hi
    have hall : i ∈ A.val ∪ B.val ∪ T.val := by
      change A.val ∪ B.val ∪ T.val = univ at h
      rw [h]
      exact mem_univ _
    exact (mem_union.mp hall).resolve_left (mem_sdiff.mp hi).2
  · intro h
    apply eq_univ_of_forall
    intro i
    by_cases hi : i ∈ A.val ∪ B.val
    · exact mem_union_left _ hi
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨mem_univ _, hi⟩))

private theorem exchange_union (p q : Fin 7) (D : Finset (Fin 7)) :
    insert p D ∪ insert q D = insert p (insert q D) := by
  ext i
  simp only [mem_union, mem_insert]
  tauto

private theorem completion_eq_outside {A B T : Triple} (hcard : (A.val ∪ B.val).card = 4)
    (h : Covers A B T) : T.val = univ \ (A.val ∪ B.val) := by
  have hout : (univ \ (A.val ∪ B.val)).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), hcard]
    decide
  exact (eq_of_subset_of_card_le ((covers_iff_outside A B T).mp h)
    (by rw [T.property, hout])).symm

private theorem link_eq_unique {x : Triple → ℝ} {A B T : Triple}
    (hT : Covers A B T) (hu : ∀ V, Covers A B V → V = T) : link x A B = x T := by
  unfold link
  rw [sum_eq_single T]
  · simp [indicator, hT]
  · intro V _ hV
    have hn : ¬ Covers A B V := fun h => hV (hu V h)
    simp [indicator, hn]
  · simp

private theorem form_sub_self (x u v : Triple → ℝ) :
    form indicator (u - v) (u - v) x =
      form indicator u u x - 2 * form indicator u v x + form indicator v v x := by
  have hcomm := form_swap₁ indicator_symm v u x
  simp only [form, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub] at hcomm ⊢
  linarith

set_option maxHeartbeats 1600000 in
/-- A pair-covered maximizing support contains no rectangle. -/
theorem no_rectangle_of_max {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    (hp : PairCompletion (support x)) : ¬ Rectangle (support x) := by
  rintro ⟨p, q, D, E, hpq, hDE, hD, hE, hpD, hqD, hpE, hqE,
    A, B, C, F, hA, hB, hC, hF, hsA, hsB, hsC, hsF⟩
  have hAB : A ≠ B := by
    intro heq
    have h := congrArg Subtype.val heq
    rw [hA, hB] at h
    have hm : p ∈ insert q D := h ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).elim hpq hpD
  have hCF : C ≠ F := by
    intro heq
    have h := congrArg Subtype.val heq
    rw [hC, hF] at h
    have hm : p ∈ insert q E := h ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).elim hpq hpE
  obtain ⟨T, hsT, hT⟩ := hp A hsA B hsB hAB
  obtain ⟨V, hsV, hV⟩ := hp C hsC F hsF hCF
  have hab : A.val ∪ B.val = insert p (insert q D) := by rw [hA, hB, exchange_union]
  have hcf : C.val ∪ F.val = insert p (insert q E) := by rw [hC, hF, exchange_union]
  have hcardAB : (A.val ∪ B.val).card = 4 := by
    rw [hab, card_insert_of_notMem (by simp [hpq, hpD]), card_insert_of_notMem hqD, hD]
  have hcardCF : (C.val ∪ F.val).card = 4 := by
    rw [hcf, card_insert_of_notMem (by simp [hpq, hpE]), card_insert_of_notMem hqE, hE]
  have hTout := completion_eq_outside hcardAB hT
  have hVout := completion_eq_outside hcardCF hV
  have hTV : T ≠ V := by
    intro heq
    have hout := hTout.symm.trans ((congrArg Subtype.val heq).trans hVout)
    rw [hab, hcf] at hout
    apply hDE
    ext i
    by_cases hip : i = p
    · simp [hip, hpD, hpE]
    by_cases hiq : i = q
    · simp [hiq, hqD, hqE]
    have hi := Finset.ext_iff.mp hout i
    exact not_iff_not.mp (by simpa [hip, hiq] using hi)
  have hcross : A.val ∪ F.val = B.val ∪ C.val := by
    rw [hA, hB, hC, hF]
    ext i
    simp only [mem_union, mem_insert]
    tauto
  have bound_from_subset {I J K M : Triple} (hsub : I.val ∪ J.val ⊆ K.val ∪ M.val)
      {W : Triple} (h : Covers I J W) : Covers K M W := by
    apply eq_univ_of_forall
    intro i
    have hi : i ∈ I.val ∪ J.val ∪ W.val := by
      change I.val ∪ J.val ∪ W.val = univ at h
      rw [h]
      exact mem_univ _
    exact (mem_union.mp hi).elim
      (fun hi => mem_union_left _ (hsub hi)) (mem_union_right _)
  have hACE : A.val ∪ C.val ⊆ A.val ∪ F.val := by
    rw [hA, hC, hF]
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_union_left _ h
    · exact (mem_insert.mp h).elim (fun h => mem_union_left _ (mem_insert.mpr (Or.inl h)))
        (fun h => mem_union_right _ (mem_insert_of_mem h))
  have hBFE : B.val ∪ F.val ⊆ A.val ∪ F.val := by
    rw [hA, hB, hF]
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (mem_insert.mp h).elim (fun h => mem_union_right _ (mem_insert.mpr (Or.inl h)))
        (fun h => mem_union_left _ (mem_insert_of_mem h))
    · exact mem_union_right _ h
  have hABsub : A.val ∪ B.val ⊆ A.val ∪ F.val := by
    rw [hA, hB, hF]
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_union_left _ h
    · exact (mem_insert.mp h).elim (fun h => mem_union_right _ (mem_insert.mpr (Or.inl h)))
        (fun h => mem_union_left _ (mem_insert_of_mem h))
  have hCFsub : C.val ∪ F.val ⊆ A.val ∪ F.val := by
    rw [hA, hC, hF]
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (mem_insert.mp h).elim (fun h => mem_union_left _ (mem_insert.mpr (Or.inl h)))
        (fun h => mem_union_right _ (mem_insert_of_mem h))
    · exact mem_union_right _ h
  let u := exchange A B
  let v := exchange C F
  have diagA : form indicator u u x = -2 * x T := by
    rw [form_exchange_self, link_eq_unique hT]
    intro W hW
    exact Subtype.ext ((completion_eq_outside hcardAB hW).trans hTout.symm)
  have diagB : form indicator v v x = -2 * x V := by
    rw [form_exchange_self, link_eq_unique hV]
    intro W hW
    exact Subtype.ext ((completion_eq_outside hcardCF hW).trans hVout.symm)
  let m : Triple → ℝ := fun W =>
    indicator A C W - indicator A F W - indicator B C W + indicator B F W
  have hm_nonpos (W : Triple) : m W ≤ 0 := by
    have heq : Covers A F W ↔ Covers B C W := by simp only [Covers, hcross]
    by_cases hh : Covers A F W
    · by_cases h₁ : Covers A C W <;> by_cases h₂ : Covers B F W <;>
        norm_num [m, indicator, hh, heq.mp hh, h₁, h₂]
    · have h₁ : ¬ Covers A C W := fun h => hh (bound_from_subset hACE h)
      have h₂ : ¬ Covers B F W := fun h => hh (bound_from_subset hBFE h)
      have hcross' : ¬ Covers B C W := fun h => hh (heq.mpr h)
      simp [m, indicator, hh, hcross', h₁, h₂]
  have hm_completion (W : Triple) (hpW : p ∉ W.val) (hqW : q ∉ W.val)
      (hW : Covers A F W) : m W = -2 := by
    have hW' : Covers B C W := by
      simpa only [Covers, hcross] using hW
    have hl : ¬ Covers A C W := by
      intro hh
      have hq' : q ∈ A.val ∪ C.val ∪ W.val := by
        change A.val ∪ C.val ∪ W.val = univ at hh
        rw [hh]
        exact mem_univ _
      simp [hA, hC, hpq.symm, hqD, hqE, hqW] at hq'
    have hr : ¬ Covers B F W := by
      intro hh
      have hp' : p ∈ B.val ∪ F.val ∪ W.val := by
        change B.val ∪ F.val ∪ W.val = univ at hh
        rw [hh]
        exact mem_univ _
      simp [hB, hF, hpq, hpD, hpE, hpW] at hp'
    norm_num [m, indicator, hl, hr, hW, hW']
  have hmT : m T = -2 := hm_completion T (by simp [hTout, hab]) (by simp [hTout, hab])
    (bound_from_subset hABsub hT)
  have hmV : m V = -2 := hm_completion V (by simp [hVout, hcf]) (by simp [hVout, hcf])
    (bound_from_subset hCFsub hV)
  have hmix : form indicator u v x ≤ -2 * x T - 2 * x V := by
    have hform : form indicator u v x = ∑ W, x W * m W := by
      simp only [form_exchange_exchange, link, m, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib, u, v]
    rw [hform]
    calc
      _ ≤ ∑ W, ((Pi.single T (-2 * x T) : Triple → ℝ) W + (Pi.single V (-2 * x V) : Triple → ℝ) W) := by
        apply sum_le_sum
        intro W _
        by_cases ht : W = T
        · subst W
          simp [hmT, Pi.single_eq_of_ne hTV, mul_comm]
        by_cases hv : W = V
        · subst W
          simp [hmV, Pi.single_eq_of_ne hTV.symm, mul_comm]
        · simpa [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne hv] using
            mul_nonpos_of_nonneg_of_nonpos (hx.1 W) (hm_nonpos W)
      _ = _ := by simp [sum_add_distrib, sub_eq_add_neg]
  have hm' : ∀ y ∈ stdSimplex ℝ Triple, form indicator y y y ≤ form indicator x x x := by
    simpa only [probability_eq_form] using hm
  have hq := quadratic_nonpos indicator_symm (d := u - v) hx hm'
    (by simp [u, v, sum_sub_distrib, sum_exchange]) (by
      intro W hW
      by_cases hu : u W = 0
      · apply exchange_supported hsC hsF W
        intro hv
        exact hW (by simp [Pi.sub_apply, hu, show v W = 0 from hv])
      · exact exchange_supported hsA hsB W hu)
  rw [form_sub_self, diagA, diagB] at hq
  linarith [(mem_support x).mp hsT, (mem_support x).mp hsV]

/-- The finite condition used to rule out intersecting supports. -/
def HasDisjointPair (S : Finset Triple) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, Disjoint A.val B.val

private theorem intersecting_completion {A B C : Triple}
    (hab : ¬ Disjoint A.val B.val) (hac : ¬ Disjoint A.val C.val)
    (hbc : ¬ Disjoint B.val C.val) (hc : Covers A B C) :
    C.val = (univ \ (A.val ∪ B.val)) ∪ (A.val ∩ B.val) := by
  obtain ⟨i, hiA, hiC⟩ := Finset.not_disjoint_iff.mp hac
  obtain ⟨j, hjB, hjC⟩ := Finset.not_disjoint_iff.mp hbc
  let O := univ \ (A.val ∪ B.val)
  have hoC : O ⊆ C.val := (covers_iff_outside A B C).mp hc
  have hiO : i ∉ O := fun hi => (mem_sdiff.mp hi).2 (mem_union_left _ hiA)
  have hjO : j ∉ O := fun hj => (mem_sdiff.mp hj).2 (mem_union_right _ hjB)
  have hsub : insert i O ⊆ C.val := insert_subset hiC hoC
  have huu := card_union_add_card_inter A.val B.val
  have hio := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ B.val))
  have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hab)
  have htop : (univ : Finset (Fin 7)).card = 7 := by decide
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hiO, C.property] at hle
  rw [A.property, B.property] at huu
  rw [htop] at hio
  have hout : O.card = 2 := by
    dsimp only [O] at hle ⊢
    omega
  have hC : insert i O = C.val :=
    eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hiO, hout, C.property])
  have hji : j = i := (mem_insert.mp (hC ▸ hjC)).resolve_right hjO
  have hiI : i ∈ A.val ∩ B.val := mem_inter.mpr ⟨hiA, hji ▸ hjB⟩
  have hI : ({i} : Finset (Fin 7)) = A.val ∩ B.val := by
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hiI)
    rw [card_singleton]
    dsimp only [O] at hout
    omega
  rw [← hI, union_singleton, hC]

private theorem supported_completion_unique {x : Triple → ℝ}
    (hn : ¬ HasDisjointPair (support x)) {A B C D : Triple}
    (hA : A ∈ support x) (hB : B ∈ support x)
    (hC : C ∈ support x) (hD : D ∈ support x)
    (hc : Covers A B C) (hd : Covers A B D) : C = D := by
  have hn' (I J : Triple) (hi : I ∈ support x) (hj : J ∈ support x) :
      ¬ Disjoint I.val J.val := fun h => hn ⟨I, hi, J, hj, h⟩
  exact Subtype.ext ((intersecting_completion (hn' A B hA hB) (hn' A C hA hC)
    (hn' B C hB hC) hc).trans
    (intersecting_completion (hn' A B hA hB) (hn' A D hA hD) (hn' B D hB hD) hd).symm)

private noncomputable def partialLink (x : Triple → ℝ) (A : Triple) :=
  ∑ B, x B * link x A B

private theorem form_exchange_linear (x : Triple → ℝ) (A B : Triple) :
    form indicator (exchange A B) x x = partialLink x A - partialLink x B := by
  have eval (a : Triple) (f : Triple → ℝ) :
      (∑ i, (Pi.single a 1 : Triple → ℝ) i * f i) = f a := by
    rw [sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp only [form, exchange, Pi.sub_apply, sub_mul, sum_sub_distrib, eval, partialLink, link]

private theorem partialLink_eq_probability {x : Triple → ℝ}
    (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    {A : Triple} (hA : A ∈ support x) : partialLink x A = probability x := by
  have hm' : ∀ y ∈ stdSimplex ℝ Triple, form indicator y y y ≤ form indicator x x x := by
    simpa only [probability_eq_form] using hm
  have hterm (B : Triple) : x B * partialLink x B = x B * partialLink x A := by
    by_cases h : B ∈ support x
    · have hlin := linear_zero indicator_symm hx hm' (sum_exchange B A) (exchange_supported h hA)
      rw [form_exchange_linear, sub_eq_zero] at hlin
      rw [hlin]
    · have hzero : x B = 0 := le_antisymm (le_of_not_gt (fun hp => h ((mem_support x).mpr hp))) (hx.1 B)
      simp [hzero]
  rw [probability_eq_form]
  change partialLink x A = ∑ B, x B * partialLink x B
  simp only [hterm, ← sum_mul, hx.2, one_mul]

private theorem weight_eq_zero {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    {A : Triple} (h : A ∉ support x) : x A = 0 :=
  le_antisymm (le_of_not_gt (fun hp => h ((mem_support x).mpr hp))) (hx.1 A)

private theorem sum_on_support {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (f : Triple → ℝ) :
    (∑ A ∈ support x, x A * f A) = ∑ A, x A * f A := by
  apply sum_subset (subset_univ _)
  intro A _ hA
  simp [weight_eq_zero hx hA]

set_option maxHeartbeats 1600000 in
/-- At probability at least one third, a maximizing support has a disjoint pair. -/
theorem hasDisjointPair_of_max {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    (hl : 1 / 3 ≤ probability x) : HasDisjointPair (support x) := by
  by_contra hn
  have hs : ∑ A ∈ support x, x A = 1 := by
    simpa only [mul_one, hx.2] using sum_on_support hx (fun _ => 1)
  have hne : (support x).Nonempty := by
    by_contra hh
    simp [not_nonempty_iff_eq_empty.mp hh] at hs
  obtain ⟨M, hM, hmax⟩ := exists_max_image (support x) x hne
  have hfilter {A B : Triple} (hA : A ∈ support x) (hB : B ∈ support x) :
      ∀ C ∈ (support x).filter (Covers A B), ∀ D ∈ (support x).filter (Covers A B), C = D := by
    intro C hc D hd
    exact supported_completion_unique hn hA hB (mem_filter.mp hc).1 (mem_filter.mp hd).1
      (mem_filter.mp hc).2 (mem_filter.mp hd).2
  have hlink (A B : Triple) : link x A B = ∑ C ∈ (support x).filter (Covers A B), x C := by
    rw [link, ← sum_on_support hx (indicator A B), sum_filter]
    apply sum_congr rfl
    intro C _
    by_cases hh : Covers A B C <;> simp [indicator, hh]
  have hlink_le (A B : Triple) (hA : A ∈ support x) (hB : B ∈ support x) :
      link x A B ≤ x M := by
    rw [hlink]
    by_cases h : ((support x).filter (Covers A B)).Nonempty
    · obtain ⟨C, hC⟩ := h
      have heq : (support x).filter (Covers A B) = {C} := by
        ext D
        exact ⟨fun hD => mem_singleton.mpr (hfilter hA hB D hD C hC),
          fun hD => (mem_singleton.mp hD).symm ▸ hC⟩
      simpa only [heq, sum_singleton] using hmax C (mem_filter.mp hC).1
    · simp [not_nonempty_iff_eq_empty.mp h, hx.1 M]
  have hQ : partialLink x M = probability x := partialLink_eq_probability hx hm hM
  have hmass : 1 / 3 ≤ x M := by
    have hp : probability x ≤ x M := by
      rw [← hQ, partialLink, ← sum_on_support hx (link x M)]
      calc
        _ ≤ ∑ B ∈ support x, x B * x M :=
          sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (hlink_le M B hM hB) (hx.1 B)
        _ = _ := by rw [← sum_mul, hs, one_mul]
    exact hl.trans hp
  let R := (support x).erase M
  have hRsum : ∑ B ∈ R, x B = 1 - x M := by
    have h := sum_erase_add (support x) x hM
    rw [hs] at h
    change (∑ B ∈ R, x B) + x M = 1 at h
    linarith
  have hcover_ne₁ {B C : Triple} (h : Covers M B C) : C ≠ M := by
    intro hCM
    have hc : Covers M C B := by simpa only [Covers, union_assoc, union_comm B.val C.val] using h
    exact covers_ne hc hCM.symm
  have hcover_ne₂ {B C : Triple} (h : Covers M B C) : C ≠ B := by
    intro hCB
    have hc : Covers B C M := by simpa only [Covers, union_assoc, union_left_comm, union_comm] using h
    exact covers_ne hc hCB.symm
  have hLR (B : Triple) : link x M B = ∑ C ∈ R.filter (Covers M B), x C := by
    rw [hlink]
    congr 1
    ext C
    simp only [mem_filter, R, mem_erase]
    exact ⟨fun ⟨hC, hh⟩ => ⟨⟨hcover_ne₁ hh, hC⟩, hh⟩, fun ⟨⟨_, hC⟩, hh⟩ => ⟨hC, hh⟩⟩
  have hQR : partialLink x M = ∑ B ∈ R, x B * link x M B := by
    rw [partialLink, ← sum_on_support hx (link x M)]
    have h := sum_erase_add (support x) (fun B => x B * link x M B) hM
    simpa only [link_self, mul_zero, add_zero] using h.symm
  have hoff : partialLink x M ≤ (1 - x M)^2 - ∑ B ∈ R, x B ^ 2 := by
    rw [hQR]
    calc
      _ ≤ ∑ B ∈ R, x B * (1 - x M - x B) := by
        apply sum_le_sum
        intro B hB
        apply mul_le_mul_of_nonneg_left _ (hx.1 B)
        rw [hLR]
        have hsum := sum_erase_add R x hB
        rw [hRsum] at hsum
        have hle : (∑ C ∈ R.filter (Covers M B), x C) ≤ ∑ C ∈ R.erase B, x C :=
          sum_le_sum_of_subset_of_nonneg (fun C hC =>
            mem_erase.mpr ⟨hcover_ne₂ (mem_filter.mp hC).2, (mem_filter.mp hC).1⟩)
            (fun C _ _ => hx.1 C)
        linarith
      _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hRsum, pow_two]
  have hdiag : partialLink x M ≤ ∑ B ∈ R, x B ^ 2 := by
    have hsym (B C : Triple) : Covers M B C ↔ Covers M C B := by
      simp only [Covers, union_assoc, union_comm B.val C.val]
    let g (B C : Triple) := if Covers M B C then x B * x C else 0
    let k (B C : Triple) := if Covers M B C then x B ^ 2 else 0
    have hg : partialLink x M = ∑ B ∈ R, ∑ C ∈ R, g B C := by
      simp only [hQR, hLR, g, sum_filter, mul_sum, mul_ite, mul_zero]
    have hrow (B : Triple) (hB : B ∈ R) : (∑ C ∈ R, k B C) ≤ x B ^ 2 := by
      simp only [k, ← sum_filter]
      by_cases h : (R.filter (Covers M B)).Nonempty
      · obtain ⟨C, hC⟩ := h
        have heq : R.filter (Covers M B) = {C} := by
          ext D
          constructor
          · intro hD
            apply mem_singleton.mpr
            exact supported_completion_unique hn hM (mem_of_mem_erase hB)
              (mem_of_mem_erase (mem_filter.mp hD).1) (mem_of_mem_erase (mem_filter.mp hC).1)
              (mem_filter.mp hD).2 (mem_filter.mp hC).2
          · intro hD
            exact (mem_singleton.mp hD).symm ▸ hC
        simp only [heq, sum_singleton, le_refl]
      · simpa only [not_nonempty_iff_eq_empty.mp h, sum_empty] using sq_nonneg (x B)
    have hswap : (∑ B ∈ R, ∑ C ∈ R, k C B) = ∑ B ∈ R, ∑ C ∈ R, k B C := sum_comm
    have htwo : 2 * partialLink x M ≤ 2 * (∑ B ∈ R, ∑ C ∈ R, k B C) := by
      have hterm (B C : Triple) : 2 * g B C ≤ k B C + k C B := by
        by_cases hh : Covers M B C
        · simp only [g, k, if_pos hh, if_pos ((hsym B C).mp hh)]
          nlinarith [sq_nonneg (x B - x C)]
        · have hn' : ¬ Covers M C B := fun h => hh ((hsym B C).mpr h)
          simp [g, k, hh, hn']
      have hsum := sum_le_sum (s := R) (fun B _ =>
        sum_le_sum (s := R) (fun C _ => hterm B C))
      simpa only [← mul_sum, sum_add_distrib, hswap, two_mul, ← hg] using hsum
    have hsum := sum_le_sum hrow
    linarith
  have hnM : 0 ≤ 1 - x M := by
    rw [← hRsum]
    exact sum_nonneg fun B _ => hx.1 B
  have hsq : (1 - x M)^2 ≤ (2 / 3)^2 := by
    apply pow_le_pow_left₀ hnM _ 2
    linarith
  linarith

/-- The finite classification need only bound the objective on these supports. -/
theorem upper_bound_of_reduced
    (h : ∀ x ∈ stdSimplex ℝ Triple, PairCompletion (support x) →
      (¬ Rectangle (support x)) → HasDisjointPair (support x) → probability x ≤ 1 / 3) :
    ∀ x ∈ stdSimplex ℝ Triple, probability x ≤ 1 / 3 := by
  obtain ⟨w, hw, hm, hmin⟩ := exists_support_minimal_maximizer
  have hbound : probability w ≤ 1 / 3 := by
    by_contra! hlt
    have hp := pairCompletion_of_minimal hw hm hmin
    exact (not_lt_of_ge (h w hw hp (no_rectangle_of_max hw hm hp)
      (hasDisjointPair_of_max hw hm hlt.le))) hlt
  exact fun x hx => (hm x hx).trans hbound

/-- Ordered two-draw coverage when the first draw is fixed. The directional
derivative of the three-draw objective is three times the difference of these masses. -/
noncomputable def completionMass (x : Triple → ℝ) (A : Triple) : ℝ :=
  ∑ B, ∑ C, if Covers A B C then x B * x C else 0

private theorem completionMass_eq_partialLink (x : Triple → ℝ) (A : Triple) :
    completionMass x A = partialLink x A := by
  change (∑ B, ∑ C, if Covers A B C then x B * x C else 0) =
    ∑ B, x B * ∑ C, x C * (if Covers A B C then 1 else 0)
  simp only [mul_sum]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro C _
  split <;> simp_all

/-- Each positive coordinate of a maximizer has the same completion mass. -/
private theorem completionMass_of_max {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    {A : Triple} (hA : A ∈ support x) : completionMass x A = probability x := by
  rw [completionMass_eq_partialLink]
  exact partialLink_eq_probability hx hm hA

/-- Transfer the entire mass at `B` to `A`. -/
noncomputable def transfer (x : Triple → ℝ) (A B : Triple) : Triple → ℝ :=
  x + x B • exchange A B

/-- Total mass of draws completing the two fixed triples. -/
noncomputable def pairCompletionMass (x : Triple → ℝ) (A B : Triple) : ℝ :=
  ∑ C, if Covers A B C then x C else 0

private theorem pairCompletionMass_eq_link (x : Triple → ℝ) (A B : Triple) :
    pairCompletionMass x A B = link x A B := by
  apply sum_congr rfl
  intro C _
  change (if Covers A B C then x C else 0) =
    x C * (if Covers A B C then 1 else 0)
  split <;> simp

theorem probability_along_transfer (x : Triple → ℝ) (A B : Triple) (t : ℝ) :
    probability (x + t • exchange A B) =
      probability x + 3 * t * (completionMass x A - completionMass x B) -
        6 * t ^ 2 * pairCompletionMass x A B := by
  have hc : link (exchange A B) A B = 0 := by
    apply sum_eq_zero
    intro C _
    by_cases hc : Covers A B C
    · have hCA : C ≠ A := by
        intro h
        subst C
        exact covers_ne (by simpa [Covers, union_assoc,
          union_left_comm, union_comm] using hc : Covers A A B) rfl
      have hCB : C ≠ B := by
        intro h
        subst C
        exact covers_ne (by simpa [Covers, union_assoc,
          union_left_comm, union_comm] using hc : Covers B B A) rfl
      change ((Pi.single A 1 : Triple → ℝ) C - (Pi.single B 1 : Triple → ℝ) C) * (if Covers A B C then 1 else 0) = 0
      simp [Pi.single_eq_of_ne hCA, Pi.single_eq_of_ne hCB]
    · change exchange A B C * (if Covers A B C then 1 else 0) = 0
      simp [hc]
  have hcub : form indicator (exchange A B) (exchange A B)
      (exchange A B) = 0 := by
    rw [form_exchange_self, hc, mul_zero]
  rw [probability_eq_form,
    form_expand indicator_symm,
    hcub, form_exchange_linear,
    form_exchange_self, ← (probability_eq_form x),
    ← completionMass_eq_partialLink, ← completionMass_eq_partialLink,
    pairCompletionMass_eq_link]
  ring

/-- An uncovered positive pair admits an objective-preserving transfer to a simplex
endpoint, erasing exactly the donor. Every point on the transfer line has the same cubic. -/
theorem transfer_of_uncovered {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    {A B : Triple} (hA : A ∈ support x) (hB : B ∈ support x) (hAB : A ≠ B)
    (hn : ¬ ∃ C ∈ support x, Covers A B C) :
    transfer x A B ∈ stdSimplex ℝ Triple ∧
      support (transfer x A B) = (support x).erase B ∧
      ∀ t : ℝ, probability (x + t • exchange A B) = probability x := by
  have hlink : link x A B = 0 :=
    link_zero_of_no_completion
    (fun T hT => (mem_support x).mpr (lt_of_le_of_ne (hx.1 T) hT.symm)) hn
  have hval (t : ℝ) : probability (x + t • exchange A B) = probability x := by
    rw [probability_along_transfer, completionMass_of_max hx hm hA,
      completionMass_of_max hx hm hB, pairCompletionMass_eq_link, hlink]
    ring
  have hyA : transfer x A B A = x A + x B := by
    simp [transfer, exchange, Pi.single_eq_of_ne hAB]
  have hyB : transfer x A B B = 0 := by
    simp [transfer, exchange, Pi.single_eq_of_ne hAB.symm]
  have hyother (i : Triple) (hiA : i ≠ A) (hiB : i ≠ B) : transfer x A B i = x i := by
    simp [transfer, exchange, Pi.single_eq_of_ne hiA, Pi.single_eq_of_ne hiB]
  refine ⟨⟨fun i => ?_, ?_⟩, ?_, hval⟩
  · by_cases hiA : i = A
    · rw [hiA, hyA]
      exact add_nonneg (hx.1 A) (hx.1 B)
    by_cases hiB : i = B
    · simp [hiB, hyB]
    · rw [hyother i hiA hiB]
      exact hx.1 i
  · simp [transfer, sum_add_distrib, ← mul_sum, exchange, sum_sub_distrib, hx.2]
  · ext i
    by_cases hiB : i = B
    · simp [hiB, mem_support, hyB]
    by_cases hiA : i = A
    · subst i
      have hp := (mem_support x).mp hA
      simp [mem_support, hyA, hAB, hp, add_pos_of_pos_of_nonneg hp (hx.1 B)]
    · simp [mem_support, hyother i hiA hiB, hiB]

end ZderzhikovSupport
