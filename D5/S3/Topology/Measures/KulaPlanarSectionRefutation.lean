/- GID: D5/S3/Topology/Measures/KulaPlanarSectionRefutation
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/KulaPlanarSectionRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/Measures/KulaPlanarSectionRefutation.claim; result=D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result; claim=D5/S3/Topology/Measures/KulaPlanarSectionRefutation.claim
   digest: A planar achievement section with an isolated point and an interval -/

import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-!
Kula–Nowakowski, Question 6.1 (arXiv:2312.08155v1), and
Głąb–Prus-Wiśniowski, Problem 26 (arXiv:2512.17285v1).
All planar subsums use the same subset of the original natural indices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped BigOperators Topology

namespace D5.S3.Topology.Measures.KulaPlanarSectionRefutation

/-- The planar achievement set of the two coordinate sequences. -/
def achievement (x y : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ A : Set ℕ, HasSum (fun n : A => x n.val) p.1 ∧
    HasSum (fun n : A => y n.val) p.2}

/-- Independent digits from a fixed finite real alphabet, with the source's
absolute summability and coefficient ordering. -/
def IsPSums (S : Set ℝ) : Prop :=
  ∃ (P : Finset ℝ) (a : ℕ → ℝ), Summable (fun n => |a n|) ∧
    (∀ n, |a (n + 1)| ≤ |a n| ∧ 0 < |a (n + 1)|) ∧
    S = {z | ∃ d : ℕ → ℝ, (∀ n, d n ∈ P) ∧ HasSum (fun n => d n * a n) z}

/-- Problem 26 in its universal form, for every vertical section. -/
def claim : Prop :=
  ∀ x y : ℕ → ℝ, Summable (fun n => |x n|) → Summable (fun n => |y n|) →
    ∀ c : ℝ, IsPSums {z | (c, z) ∈ achievement x y}

private noncomputable def q (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 1))⁻¹

private lemma q_pos (n : ℕ) : 0 < q n := by
  unfold q
  positivity

private lemma q_summable : Summable q := by
  convert (Real.summable_ofDigitsTerm (digits := fun _ => (1 : Fin 2))) using 1
  funext n
  simp [q, Real.ofDigitsTerm]

private lemma q_sum : (∑' n, q n) = 1 := by
  simpa [q, Real.ofDigits, Real.ofDigitsTerm] using
    (Real.ofDigits_const_last_eq_one' (b := 2) (by decide))

private noncomputable def x : ℕ → ℝ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then q (n / 2) else 0

private noncomputable def y : ℕ → ℝ
  | 0 => -1
  | n + 1 => q (n / 2)

private lemma x_first (n : ℕ) : x (2 * n + 1) = q n := by
  have h₁ : 2 * n % 2 = 0 := by omega
  have h₂ : 2 * n / 2 = n := by omega
  simp [x, h₁, h₂]

private lemma x_second (n : ℕ) : x (2 * n + 2) = 0 := by
  have h : (2 * n + 1) % 2 ≠ 0 := by omega
  change (if (2 * n + 1) % 2 = 0 then q ((2 * n + 1) / 2) else 0) = 0
  simp [h]

private lemma y_first (n : ℕ) : y (2 * n + 1) = q n := by
  simp [y]

private lemma y_second (n : ℕ) : y (2 * n + 2) = q n := by
  have h : (2 * n + 1) / 2 = n := by omega
  change q ((2 * n + 1) / 2) = q n
  rw [h]

private lemma pair_index (p : ℕ × Fin 2) :
    (Nat.divModEquiv 2).symm p + 1 = 2 * p.1 + p.2.val + 1 := by
  rcases p with ⟨n, i⟩
  simp [Nat.divModEquiv_symm_apply, Nat.mul_comm]

private lemma abs_summable_of_pairs (f : ℕ → ℝ)
    (h₁ : ∀ n, |f (2 * n + 1)| ≤ q n)
    (h₂ : ∀ n, |f (2 * n + 2)| ≤ q n) :
    Summable (fun n => |f n|) := by
  apply (summable_nat_add_iff 1).mp
  apply (Nat.divModEquiv 2).symm.summable_iff.mp
  change Summable (fun p : ℕ × Fin 2 => |f ((Nat.divModEquiv 2).symm p + 1)|)
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg (f ((Nat.divModEquiv 2).symm p + 1)))
    (show ∀ p : ℕ × Fin 2, |f ((Nat.divModEquiv 2).symm p + 1)| ≤ q p.1 from ?_) ?_
  · rintro ⟨n, i⟩
    rw [pair_index]
    fin_cases i
    · simpa using h₁ n
    · simpa [Nat.add_assoc] using h₂ n
  · apply (summable_prod_of_nonneg (fun p => (q_pos p.1).le)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, Fin.sum_univ_two, two_mul] using q_summable.mul_left 2

private lemma x_abs_summable : Summable (fun n => |x n|) := by
  apply abs_summable_of_pairs
  · intro n
    rw [x_first, abs_of_pos (q_pos n)]
  · intro n
    rw [x_second, abs_zero]
    exact (q_pos n).le

private lemma y_abs_summable : Summable (fun n => |y n|) := by
  apply abs_summable_of_pairs
  · intro n
    rw [y_first, abs_of_pos (q_pos n)]
  · intro n
    rw [y_second, abs_of_pos (q_pos n)]

private lemma sum_pairs (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n, f n) = f 0 + ∑' n, (f (2 * n + 1) + f (2 * n + 2)) := by
  have ht : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have hp : Summable (fun p : ℕ × Fin 2 => f ((Nat.divModEquiv 2).symm p + 1)) :=
    (Nat.divModEquiv 2).symm.summable_iff.mpr ht
  rw [hf.tsum_eq_zero_add]
  congr 1
  rw [← (Nat.divModEquiv 2).symm.tsum_eq (fun n => f (n + 1)), hp.tsum_prod]
  apply tsum_congr
  intro n
  simp [tsum_fintype, Fin.sum_univ_two, Nat.mul_comm, Nat.add_assoc]

private lemma selected_sum (f : ℕ → ℝ) (hf : Summable f) (A : Set ℕ) :
    HasSum (fun n : A => f n.val)
      (A.indicator f 0 + ∑' n, (A.indicator f (2 * n + 1) +
        A.indicator f (2 * n + 2))) := by
  have he := sum_pairs (A.indicator f) (hf.indicator A)
  rw [← he, ← tsum_subtype]
  exact (hf.subtype A).hasSum

private lemma x_tail_bounds (A : Set ℕ) :
    0 ≤ (∑' n, (A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2))) ∧
    (∑' n, (A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2))) ≤ 1 := by
  classical
  have h (n : ℕ) : 0 ≤ A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2) ∧
      A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2) ≤ q n := by
    simp only [Set.indicator_apply, x_first, x_second, ite_self, add_zero]
    split_ifs
    · exact ⟨(q_pos n).le, le_rfl⟩
    · exact ⟨le_rfl, (q_pos n).le⟩
  refine ⟨tsum_nonneg (fun n => (h n).1), ?_⟩
  rw [← q_sum]
  exact (Summable.of_nonneg_of_le (fun n => (h n).1) (fun n => (h n).2)
    q_summable).tsum_le_tsum (fun n => (h n).2) q_summable

private lemma tails_compare (A : Set ℕ) :
    (∑' n, (A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2))) ≤
    ∑' n, (A.indicator y (2 * n + 1) + A.indicator y (2 * n + 2)) := by
  classical
  have h (n : ℕ) :
      0 ≤ A.indicator y (2 * n + 1) + A.indicator y (2 * n + 2) ∧
      A.indicator y (2 * n + 1) + A.indicator y (2 * n + 2) ≤ 2 * q n ∧
      A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2) ≤
        A.indicator y (2 * n + 1) + A.indicator y (2 * n + 2) ∧
      0 ≤ A.indicator x (2 * n + 1) + A.indicator x (2 * n + 2) := by
    simp only [Set.indicator_apply, x_first, x_second, y_first, y_second, ite_self, add_zero]
    split_ifs <;> constructor <;> try linarith [q_pos n]
    all_goals constructor <;> try linarith [q_pos n]
    all_goals constructor <;> linarith [q_pos n]
  have hy := Summable.of_nonneg_of_le (fun n => (h n).1) (fun n => (h n).2.1)
    (q_summable.mul_left 2)
  exact (Summable.of_nonneg_of_le (fun n => (h n).2.2.2) (fun n => (h n).2.2.1)
    hy).tsum_le_tsum (fun n => (h n).2.2.1) hy

private lemma horizontal_subset (z : ℝ) (hz : (z, 0) ∈ achievement x y) :
    z ∈ {0} ∪ Icc (1 : ℝ) 2 := by
  classical
  obtain ⟨A, hx, hy⟩ := hz
  have hx' := hx.unique (selected_sum x (summable_abs_iff.mp x_abs_summable) A)
  have hy' := hy.unique (selected_sum y (summable_abs_iff.mp y_abs_summable) A)
  have hb := x_tail_bounds A
  by_cases h0 : 0 ∈ A
  · right
    simp [Set.indicator_of_mem h0, x] at hx'
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · left
    simp [Set.indicator_of_notMem h0] at hx' hy'
    have hc := tails_compare A
    change z = 0
    linarith [hb.1]

private noncomputable def selection (d : ℕ → Fin 2) : Set ℕ :=
  {0} ∪ {k | ∃ n, (k = 2 * n + 1 ∧ d n = 1) ∨ (k = 2 * n + 2 ∧ d n = 0)}

private lemma selection_first (d : ℕ → Fin 2) (n : ℕ) :
    2 * n + 1 ∈ selection d ↔ d n = 1 := by
  simp only [selection, mem_union, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (h | ⟨m, h | h⟩)
    · omega
    · obtain rfl : n = m := by omega
      exact h.2
    · omega
  · intro h
    exact Or.inr ⟨n, Or.inl ⟨rfl, h⟩⟩

private lemma selection_second (d : ℕ → Fin 2) (n : ℕ) :
    2 * n + 2 ∈ selection d ↔ d n = 0 := by
  simp only [selection, mem_union, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (h | ⟨m, h | h⟩)
    · omega
    · omega
    · obtain rfl : n = m := by omega
      exact h.2
  · intro h
    exact Or.inr ⟨n, Or.inr ⟨rfl, h⟩⟩

private lemma selection_pair (d : ℕ → Fin 2) (n : ℕ) :
    (selection d).indicator x (2 * n + 1) + (selection d).indicator x (2 * n + 2) =
      Real.ofDigitsTerm d n ∧
    (selection d).indicator y (2 * n + 1) + (selection d).indicator y (2 * n + 2) =
      q n := by
  classical
  simp only [Set.indicator_apply, selection_first, selection_second, x_first, x_second,
    y_first, y_second, ite_self, add_zero]
  have hd : d n = 0 ∨ d n = 1 := by omega
  rcases hd with hd | hd <;> simp [hd, Real.ofDigitsTerm, q]

private lemma horizontal_section :
    {z : ℝ | (z, 0) ∈ achievement x y} = {0} ∪ Icc (1 : ℝ) 2 := by
  ext z
  constructor
  · exact horizontal_subset z
  · classical
    rintro (hz | hz)
    · have hz' : z = 0 := hz
      subst z
      exact ⟨∅, hasSum_empty, hasSum_empty⟩
    · obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2)
        (show z - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      have h0 : 0 ∈ selection d := Or.inl rfl
      have hx := selected_sum x (summable_abs_iff.mp x_abs_summable) (selection d)
      have hy := selected_sum y (summable_abs_iff.mp y_abs_summable) (selection d)
      have hx' : (∑' n, ((selection d).indicator x (2 * n + 1) +
          (selection d).indicator x (2 * n + 2))) = z - 1 := by
        simp_rw [(selection_pair d _).1]
        exact hd
      have hy' : (∑' n, ((selection d).indicator y (2 * n + 1) +
          (selection d).indicator y (2 * n + 2))) = 1 := by
        simp_rw [(selection_pair d _).2]
        exact q_sum
      rw [hx', Set.indicator_of_mem h0] at hx
      rw [hy', Set.indicator_of_mem h0] at hy
      change HasSum _ (1 + (z - 1)) at hx
      change HasSum _ (-1 + 1) at hy
      refine ⟨selection d, ?_, ?_⟩
      · convert hx using 1
        ring
      · simpa using hy

private lemma vertical_swap :
    {z : ℝ | (0, z) ∈ achievement y x} = {z : ℝ | (z, 0) ∈ achievement x y} := by
  ext z
  constructor <;> rintro ⟨A, h₁, h₂⟩ <;> exact ⟨A, h₂, h₁⟩

private lemma digits_summable (P : Finset ℝ) (a d : ℕ → ℝ)
    (ha : Summable (fun n => |a n|)) (hd : ∀ n, d n ∈ P) :
    Summable (fun n => d n * a n) := by
  classical
  let M : ℝ := ∑ p ∈ P, |p|
  have hb (n : ℕ) : |d n| ≤ M :=
    Finset.single_le_sum (f := fun p => |p|) (fun p _ => abs_nonneg p) (hd n)
  apply Summable.of_norm_bounded (ha.mul_left M)
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)

private lemma not_independent_digits (P : Finset ℝ) (a : ℕ → ℝ)
    (ha : Summable (fun n => |a n|)) :
    ({0} ∪ Icc (1 : ℝ) 2 : Set ℝ) ≠
      {z | ∃ d : ℕ → ℝ, (∀ n, d n ∈ P) ∧ HasSum (fun n => d n * a n) z} := by
  classical
  intro he
  have hz : (0 : ℝ) ∈ ({0} ∪ Icc (1 : ℝ) 2 : Set ℝ) := Or.inl rfl
  rw [he] at hz
  obtain ⟨d, hd, hsum⟩ := hz
  have hone : (1 : ℝ) ∈ ({0} ∪ Icc (1 : ℝ) 2 : Set ℝ) := Or.inr (by norm_num)
  rw [he] at hone
  obtain ⟨e, heP, hsum_e⟩ := hone
  have hdistinct : ∃ p ∈ P, ∃ r ∈ P, p ≠ r := by
    by_contra! h
    have hde : d = e := funext (fun n => h (d n) (hd n) (e n) (heP n))
    subst e
    have := hsum.unique hsum_e
    norm_num at this
  obtain ⟨p, hp, r, hr, hpr⟩ := hdistinct
  by_cases hlate : ∀ N : ℕ, ∃ n ≥ N, a n ≠ 0
  · let M : ℝ := ∑ t ∈ P, |t|
    have hb (t : ℝ) (ht : t ∈ P) : |t| ≤ M :=
      Finset.single_le_sum (f := fun t => |t|) (fun t _ => abs_nonneg t) ht
    have hlim := (ha.mul_left (2 * M)).tendsto_atTop_zero
    have hsmall : ∀ᶠ n in atTop, (2 * M) * |a n| < 1 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
    obtain ⟨n, hn, hna⟩ := hlate N
    let t := if d n = p then r else p
    have ht : t ∈ P := by dsimp [t]; split_ifs <;> assumption
    have htd : t ≠ d n := by
      dsimp [t]
      split_ifs with h
      · rw [h]
        exact hpr.symm
      · exact Ne.symm h
    let d' : ℕ → ℝ := Function.update d n t
    have hd' (i : ℕ) : d' i ∈ P := by
      by_cases hi : i = n
      · subst i; simpa [d'] using ht
      · simpa [d', Function.update_of_ne hi] using hd i
    have hs := digits_summable P a d ha hd
    have hs' := digits_summable P a d' ha hd'
    let z := (t - d n) * a n
    have hzsum : (∑' i, d' i * a i) = z := by
      rw [hs'.tsum_eq_add_tsum_ite n]
      have hrest : (∑' i, if i = n then 0 else d' i * a i) =
          ∑' i, if i = n then 0 else d i * a i := by
        apply tsum_congr
        intro i
        split_ifs with hi
        · rfl
        · simp [d', Function.update_of_ne hi]
      rw [hrest]
      have hzero := hs.tsum_eq_add_tsum_ite n
      rw [hsum.tsum_eq] at hzero
      simp only [d', Function.update_self]
      dsimp [z]
      linarith
    have hzmem : z ∈ ({0} ∪ Icc (1 : ℝ) 2 : Set ℝ) := by
      rw [he]
      exact ⟨d', hd', hzsum ▸ hs'.hasSum⟩
    have hzne : z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr htd) hna
    have hzlt : |z| < 1 := by
      dsimp [z]
      rw [abs_mul]
      have hbound : |t - d n| ≤ 2 * M := by
        calc
          |t - d n| ≤ |t| + |d n| := abs_sub _ _
          _ ≤ 2 * M := by linarith [hb t ht, hb (d n) (hd n)]
      exact (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans_lt (hN n hn)
    rcases hzmem with h | h
    · exact hzne h
    · linarith [h.1, le_abs_self z]
  · push_neg at hlate
    obtain ⟨N, hN⟩ := hlate
    let F : (Fin N → ↥P) → ℝ := fun b => ∑ i : Fin N, (b i : ℝ) * a i
    have hfinite : (Set.range F).Finite := Set.finite_range F
    have hsub : ({0} ∪ Icc (1 : ℝ) 2 : Set ℝ) ⊆ Set.range F := by
      rw [he]
      rintro z ⟨b, hb, hz⟩
      refine ⟨fun i => ⟨b i, hb i⟩, ?_⟩
      rw [← hz.tsum_eq, tsum_eq_sum (s := Finset.range N)]
      · exact Fin.sum_univ_eq_sum_range (fun i => b i * a i) N
      · intro i hi
        rw [hN i (by simpa using hi), mul_zero]
    exact (Icc_infinite (by norm_num : (1 : ℝ) < 2)) (hfinite.subset
      (fun _ hz => hsub (Or.inr hz)))

/-- Negative answer to Problem 26, using the swapped witness for Question 6.1. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨P, a, ha, _, hP⟩ := h y x y_abs_summable x_abs_summable 0
  rw [vertical_swap, horizontal_section] at hP
  exact not_independent_digits P a ha hP

end D5.S3.Topology.Measures.KulaPlanarSectionRefutation
