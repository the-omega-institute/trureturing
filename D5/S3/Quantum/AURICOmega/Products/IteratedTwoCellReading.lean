/- GID: D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Composing N cells by the two-cell rule is a marginal reading for all N iff 0<=eps<=1. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
import D5.S3.Quantum.AURICOmega.Products.TwoCellReading

/-! Repeated use of the two-cell rule.

The joint reading of two unit-quaternion cells with parameter `ε` is the operation
`F a b = a b + ε (1 - a) (1 - b)` applied to the two single-cell readings. Folding this operation
over the single-cell readings of `N` cells gives a reading of `N` cells. Its value does not depend
on the order of the cells. The affine map `g k = k - ε (1 - k)` turns the operation into
multiplication, so for `ε ≠ -1` the reading is `(ε + ∏ a, g kₐ) / (1 + ε)`. For every `ε` the
reading is a mixture of products of cell overlaps with explicit polynomial weights. For two cells
it is the joint reading with parameter `ε`.

The reading of `N ≥ 2` cells is a marginal reading exactly when `ε ≤ 1` and
`∑ j ∈ [1, N), ((1 - ε) / 2) ^ j ≤ 1`; for `N ≤ 1` it is a marginal reading for every `ε`. For
three cells the condition is `2 - √5 ≤ ε ≤ 1`. Hence the readings of all numbers of cells are
marginal readings exactly when `0 ≤ ε ≤ 1`. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.TwoCellReading

variable {N : ℕ}

/-- The two-cell rule with parameter `ε` as an operation on reading values:
`a b + ε (1 - a) (1 - b)`. -/
def twoCellRule (ε a b : ℝ) : ℝ := a * b + ε * (1 - a) * (1 - b)

/-- The reading of `N` cells: the two-cell rule of parameter `ε` folded over the single-cell
readings of the cells, starting from the reading one. -/
def iteratedReading (ε : ℝ) (N : ℕ) (x y : Fin N → unitary ℍ[ℝ]) : ℝ :=
  (List.ofFn fun a => quaternionModel.kappa (x a) (y a)).foldr (twoCellRule ε) 1

/-- The weights of the reading of `N` cells on the sets of cells:
`1 - (∑ j < N, ((1 - ε) / 2) ^ j) / 2` on the empty set and
`2 ^ (-N) (1 - ε) ^ (N - |S|) (1 + ε) ^ (|S| - 1)` on a nonempty set `S`. -/
def iteratedWeight (ε : ℝ) (N : ℕ) (S : Finset (Fin N)) : ℝ :=
  if S = ∅ then 1 - (∑ j ∈ Finset.range N, ((1 - ε) / 2) ^ j) / 2
  else (1 - ε) ^ (N - S.card) * (1 + ε) ^ (S.card - 1) / 2 ^ N

/-- The reading of `N` cells does not depend on the order of the cells. -/
theorem iteratedReading_comp_perm (ε : ℝ) (σ : Equiv.Perm (Fin N))
    (x y : Fin N → unitary ℍ[ℝ]) :
    iteratedReading ε N (x ∘ σ) (y ∘ σ) = iteratedReading ε N x y := by
  have : LeftCommutative (twoCellRule ε) := ⟨fun a b c => by simp only [twoCellRule]; ring⟩
  exact (σ.ofFn_comp_perm fun a => quaternionModel.kappa (x a) (y a)).foldr_eq 1

/-- For two cells the reading is the joint reading with parameter `ε`. -/
theorem iteratedReading_two (ε : ℝ) (x y : Fin 2 → unitary ℍ[ℝ]) :
    iteratedReading ε 2 x y = reading ε (x 0, x 1) (y 0, y 1) := by
  simp only [iteratedReading, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    twoCellRule, reading]
  simp only [Fin.succ_zero_eq_one, Fin.isValue]
  ring

/-- The map `k ↦ k - ε (1 - k)` turns the composition of a list of values into the product of
their images. -/
private theorem foldr_twoCellRule_sub (ε : ℝ) : ∀ l : List ℝ,
    l.foldr (twoCellRule ε) 1 - ε * (1 - l.foldr (twoCellRule ε) 1) =
      (l.map fun k => k - ε * (1 - k)).prod
  | [] => by simp
  | k :: l => by
    rw [List.foldr_cons, List.map_cons, List.prod_cons, ← foldr_twoCellRule_sub ε l, twoCellRule]
    ring

/-- For `ε ≠ -1` the reading of `N` cells is `(ε + ∏ a, (kₐ - ε (1 - kₐ))) / (1 + ε)`, where `kₐ`
is the single-cell reading of cell `a`. -/
theorem iteratedReading_eq_div {ε : ℝ} (hε : ε ≠ -1) (x y : Fin N → unitary ℍ[ℝ]) :
    iteratedReading ε N x y =
      (ε + ∏ a, (quaternionModel.kappa (x a) (y a) -
        ε * (1 - quaternionModel.kappa (x a) (y a)))) / (1 + ε) := by
  have h1 : 1 + ε ≠ 0 := fun h => hε (by linarith)
  have h := foldr_twoCellRule_sub ε (List.ofFn fun a => quaternionModel.kappa (x a) (y a))
  rw [List.map_ofFn, List.prod_ofFn] at h
  rw [iteratedReading, eq_div_iff h1]
  simp only [Function.comp_apply] at h
  linarith

/-- The reading of `N` cells depends continuously on the parameter. -/
private theorem continuous_iteratedReading (N : ℕ) (x y : Fin N → unitary ℍ[ℝ]) :
    Continuous fun ε => iteratedReading ε N x y := by
  unfold iteratedReading
  induction (List.ofFn fun a => quaternionModel.kappa (x a) (y a)) with
  | nil => exact continuous_const
  | cons k l ih =>
    simp only [List.foldr_cons, twoCellRule]
    fun_prop

/-- The weights of the reading of `N` cells times `1 + ε`. -/
private theorem mul_iteratedWeight (ε : ℝ) (S : Finset (Fin N)) :
    (1 + ε) * iteratedWeight ε N S =
      (if S = ∅ then ε else 0) + (1 - ε) ^ (N - S.card) * (1 + ε) ^ S.card / 2 ^ N := by
  unfold iteratedWeight
  split_ifs with hS
  · subst hS
    have h := geom_sum_mul ((1 - ε) / 2) N
    rw [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one, ← div_pow]
    linear_combination h
  · have hk : S.card = S.card - 1 + 1 :=
      (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))).symm
    rw [zero_add, hk, pow_succ, Nat.add_sub_cancel]
    ring

/-- The reading of `N` cells is the mixture of products of cell overlaps with the weights
`iteratedWeight ε N`. -/
theorem iteratedReading_eq_mixture (ε : ℝ) :
    iteratedReading ε N = mixture (iteratedWeight ε N) := by
  funext x y
  have hcont : Continuous fun e => mixture (iteratedWeight e N) x y := by
    refine continuous_finsetSum _ fun S _ => Continuous.mul ?_ continuous_const
    unfold iteratedWeight
    split_ifs
    · fun_prop
    · fun_prop
  refine congrFun (f := fun e => iteratedReading e N x y)
    (g := fun e => mixture (iteratedWeight e N) x y)
    ((continuous_iteratedReading N x y).ext_on (dense_compl_singleton (-1)) hcont ?_) ε
  intro ε hε
  have hε : ε ≠ -1 := hε
  have h1 : 1 + ε ≠ 0 := fun h => hε (by linarith)
  change iteratedReading ε N x y = mixture (iteratedWeight ε N) x y
  rw [iteratedReading_eq_div hε]
  have hfac : ∀ a, quaternionModel.kappa (x a) (y a) -
      ε * (1 - quaternionModel.kappa (x a) (y a)) =
      (1 + ε) / 2 * ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ + (1 - ε) / 2 := fun a => by
    simp only [quaternionModel]
    ring
  have hterm : ∀ S : Finset (Fin N),
      (∏ a ∈ S, (1 + ε) / 2 * ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) * ∏ _a ∈ Finset.univ \ S,
        (1 - ε) / 2 = (1 - ε) ^ (N - S.card) * (1 + ε) ^ S.card / 2 ^ N *
          ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff,
      Fintype.card_fin, div_pow, div_pow]
    have hS : S.card ≤ N := by simpa using S.card_le_univ
    rw [show (2 : ℝ) ^ N = 2 ^ S.card * 2 ^ (N - S.card) by
      rw [← pow_add, Nat.add_sub_cancel' hS]]
    field_simp
  have hw : ∀ S : Finset (Fin N),
      iteratedWeight ε N S * ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ =
      ((if S = ∅ then ε else 0) * ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ +
        (1 - ε) ^ (N - S.card) * (1 + ε) ^ S.card / 2 ^ N *
          ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) / (1 + ε) := fun S => by
    rw [eq_div_iff h1, ← add_mul, ← mul_iteratedWeight]
    ring
  simp only [hfac]
  rw [Finset.prod_add, Finset.powerset_univ, Finset.sum_congr rfl fun S _ => hterm S, mixture,
    Finset.sum_congr rfl fun S _ => hw S, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_empty, mul_one]

/-- The single-cell readings of the configuration of ones against a configuration that differs
from it in one cell. -/
private theorem kappa_one_mulSingle (a b : Fin N) (v : unitary ℍ[ℝ]) :
    quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) b)
        ((Pi.mulSingle a v : Fin N → unitary ℍ[ℝ]) b) =
      if b = a then quaternionModel.kappa 1 v else 1 := by
  split_ifs with h
  · subst h
    rw [Pi.mulSingle_eq_same, Pi.one_apply]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.one_apply, quaternionModel.kappa_self]

/-- A configuration that differs from the configuration of ones in one cell reads as that cell
alone. -/
private theorem iteratedReading_marginal (ε : ℝ) (a : Fin N) (v : unitary ℍ[ℝ]) :
    iteratedReading ε N 1 (Pi.mulSingle a v) = quaternionModel.kappa 1 v := by
  refine congrFun (f := fun e => iteratedReading e N 1 (Pi.mulSingle a v))
    (g := fun _ => quaternionModel.kappa 1 v)
    ((continuous_iteratedReading N 1 (Pi.mulSingle a v)).ext_on
      (dense_compl_singleton (-1)) continuous_const fun ε hε => ?_) ε
  have hε : ε ≠ -1 := hε
  have h1 : 1 + ε ≠ 0 := fun h => hε (by linarith)
  change iteratedReading ε N 1 (Pi.mulSingle a v) = quaternionModel.kappa 1 v
  rw [iteratedReading_eq_div hε, Finset.prod_eq_single a
    (fun b _ hb => by rw [kappa_one_mulSingle, ite_eq_right hb]; ring) (by simp),
    kappa_one_mulSingle, ite_eq_left rfl]
  field_simp
  ring

/-- The reading of `N` cells is a marginal reading exactly when its weights are nonnegative. -/
private theorem isMarginalReading_iff_weight_nonneg (ε : ℝ) :
    IsMarginalReading (iteratedReading ε N) ↔ ∀ S, 0 ≤ iteratedWeight ε N S := by
  have hm := iteratedReading_marginal (N := N) ε
  rw [iteratedReading_eq_mixture] at hm ⊢
  exact ⟨fun h => (gram_nonneg_mixture_iff _).mp h.gram,
    fun hc => ⟨mixture_translate _, (gram_nonneg_mixture_iff _).mpr hc, hm⟩⟩

/-- The reading of `N` cells is a marginal reading exactly when `N ≤ 1`, or `ε ≤ 1` and
`∑ j ∈ [1, N), ((1 - ε) / 2) ^ j ≤ 1`. -/
theorem isMarginalReading_iteratedReading_iff (ε : ℝ) (N : ℕ) :
    IsMarginalReading (iteratedReading ε N) ↔
      N ≤ 1 ∨ ε ≤ 1 ∧ ∑ j ∈ Finset.Ico 1 N, ((1 - ε) / 2) ^ j ≤ 1 := by
  rw [isMarginalReading_iff_weight_nonneg]
  rcases le_or_gt N 1 with hN | hN
  · refine iff_of_true (fun S => ?_) (Or.inl hN)
    interval_cases N
    · rw [Subsingleton.elim S ∅, iteratedWeight, ite_eq_left rfl]
      norm_num
    · unfold iteratedWeight
      split_ifs with hS
      · norm_num
      · have hc : S.card = 1 := le_antisymm (by simpa using S.card_le_univ)
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
        rw [hc]
        norm_num
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simp only [show ¬n + 2 ≤ 1 by omega, false_or]
  have hgeom : ∑ j ∈ Finset.range (n + 2), ((1 - ε) / 2) ^ j =
      1 + ∑ j ∈ Finset.Ico 1 (n + 2), ((1 - ε) / 2) ^ j := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega), pow_zero]
  constructor
  · intro hw
    have hA := hw {0, 1}
    have hcard : ({0, 1} : Finset (Fin (n + 2))).card = 2 := Finset.card_pair (by simp)
    rw [iteratedWeight, ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨0, by simp⟩), hcard,
      show n + 2 - 2 = n by omega] at hA
    have hB := hw (Finset.univ.erase 0)
    have hcardB : (Finset.univ.erase (0 : Fin (n + 2))).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    rw [iteratedWeight, ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨1, by simp⟩), hcardB,
      show n + 2 - (n + 1) = 1 by omega, pow_one, Nat.add_sub_cancel] at hB
    have hC := hw ∅
    rw [iteratedWeight, ite_eq_left rfl, hgeom] at hC
    have hl : -1 ≤ ε := by
      by_contra hlt
      have : (1 - ε) ^ n * (1 + ε) ^ (2 - 1) / 2 ^ (n + 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (by linarith) n)
          (by rw [pow_one]; linarith)) (by positivity)
      linarith
    have hu : ε ≤ 1 := by
      by_contra hgt
      have : (1 - ε) * (1 + ε) ^ n / 2 ^ (n + 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) n))
          (by positivity)
      linarith
    exact ⟨hu, by linarith⟩
  · rintro ⟨hu, hs⟩ S
    have ht : (1 - ε) / 2 ≤ ∑ j ∈ Finset.Ico 1 (n + 2), ((1 - ε) / 2) ^ j := by
      have h := Finset.single_le_sum (f := fun j => ((1 - ε) / 2) ^ j)
        (fun j _ => pow_nonneg (by linarith) j) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      rwa [pow_one] at h
    unfold iteratedWeight
    split_ifs
    · rw [hgeom]
      linarith
    · exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
        (by positivity)

/-- The numerator of the weight of the empty set factors through a geometric sum. -/
private theorem add_pow_eq_mul (ε : ℝ) (hN : 1 ≤ N) :
    ε + ((1 - ε) / 2) ^ N = (1 + ε) / 2 * (1 - ∑ j ∈ Finset.Ico 1 N, ((1 - ε) / 2) ^ j) := by
  have h := geom_sum_Ico_mul ((1 - ε) / 2) hN
  rw [pow_one] at h
  linear_combination (-1 : ℝ) * h

/-- Composing the single-cell readings by the two-cell rule gives a marginal reading for every
number of cells exactly when `0 ≤ ε ≤ 1`. -/
theorem forall_isMarginalReading_iteratedReading_iff (ε : ℝ) :
    (∀ N, IsMarginalReading (iteratedReading ε N)) ↔ 0 ≤ ε ∧ ε ≤ 1 := by
  simp only [isMarginalReading_iteratedReading_iff]
  constructor
  · intro h
    obtain ⟨hu, h2⟩ := (h 2).resolve_left (by norm_num)
    have hl : -1 ≤ ε := by
      simp only [Finset.sum_Ico_succ_top (le_refl 1), Finset.Ico_self, Finset.sum_empty,
        zero_add, pow_one] at h2
      linarith
    refine ⟨?_, hu⟩
    by_contra hneg
    rcases hl.eq_or_lt with hε | hε
    · subst hε
      have h3 := ((h 3).resolve_left (by norm_num)).2
      norm_num [Finset.sum_Ico_succ_top] at h3
    · have ht0 : 0 ≤ (1 - ε) / 2 := by linarith
      have ht1 : (1 - ε) / 2 < 1 := by linarith
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < -ε) ht1
      have hs := ((h (m + 2)).resolve_left (by omega)).2
      have key := add_pow_eq_mul ε (N := m + 2) (by omega)
      have hmono : ((1 - ε) / 2) ^ (m + 2) ≤ ((1 - ε) / 2) ^ m :=
        pow_le_pow_of_le_one ht0 ht1.le (by omega)
      nlinarith
  · rintro ⟨h0, h1⟩ N
    rcases le_or_gt N 1 with hN | hN
    · exact Or.inl hN
    refine Or.inr ⟨h1, ?_⟩
    have key := add_pow_eq_mul ε (N := N) (by omega)
    have ht : 0 ≤ ((1 - ε) / 2) ^ N := pow_nonneg (by linarith) N
    nlinarith

end D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
