/- GID: D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/FiniteCutoffs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hinge cutoffs and adjacent arm excess bounds for every arm size. -/

import D5.S3.Combinatorics.Graph.Distances.TransmissionArithmetic

/-! # Hinge cutoffs and adjacent arm excess bounds for every arm size. -/

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

def upperTerm (n beta a H : ℚ) (j : ℕ) : ℚ := H + g n a - g n j - beta

def lowerTerm (n alpha a H : ℚ) (j : ℕ) : ℚ :=
  alpha - (H + ((j : ℚ) + 1) * (n - 2 * a + j))

def excess (n alpha beta : ℚ) (a : ℕ) (H : ℚ) : ℚ :=
  (∑ j ∈ range a, max 0 (upperTerm n beta a H j)) +
    (∑ j ∈ range a, max 0 (lowerTerm n alpha a H j)) - a * alpha

private theorem support_eq_sum (n alpha beta H : ℚ) (a b u : ℕ) :
    support n alpha beta a H b u =
      (∑ j ∈ range u, upperTerm n beta a H j) +
      (∑ j ∈ range b, lowerTerm n alpha a H j) - a * alpha := by
  have hU : (∑ j ∈ range u, upperTerm n beta a H j) =
      u * (H + g n a - beta) - topPrefix n u := by
    simp only [upperTerm, sub_right_comm (H + g n a), sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, sum_g]
    ring
  have hB : (∑ j ∈ range b, lowerTerm n alpha a H j) =
      b * (alpha - H) - bottomPrefix n a b := by
    simp only [lowerTerm, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, sum_bottom]
    ring
  rw [hU, hB]
  unfold support
  ring

private theorem sum_le_positive_prefix (v : ℕ → ℚ) {c a : ℕ} (h : c ≤ a) :
    (∑ j ∈ range c, v j) ≤ ∑ j ∈ range a, max 0 (v j) := by
  calc
    (∑ j ∈ range c, v j) ≤ ∑ j ∈ range c, max 0 (v j) :=
      sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ ∑ j ∈ range a, max 0 (v j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => le_max_left _ _

private theorem support_le_excess (n alpha beta H : ℚ) {a b u : ℕ}
    (hb : b ≤ a) (hu : u ≤ a) :
    support n alpha beta a H b u ≤ excess n alpha beta a H := by
  rw [support_eq_sum, excess]
  gcongr <;> apply sum_le_positive_prefix <;> assumption

private theorem prefix_of_downset (P : ℕ → Prop) [DecidablePred P]
    (a : ℕ) (hdown : ∀ i j, i ≤ j → j < a → P j → P i) :
    ∃ c ≤ a, ∀ j < a, P j ↔ j < c := by
  induction a with
  | zero => exact ⟨0, le_rfl, fun j hj => by omega⟩
  | succ a ih =>
    by_cases h : P a
    · refine ⟨a + 1, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => ?_⟩⟩
      exact hdown j a (by omega) (by omega) h
    · obtain ⟨c, hc, hcut⟩ := ih fun i j hij hj hp => hdown i j hij (by omega) hp
      refine ⟨c, by omega, fun j hj => ?_⟩
      by_cases hj' : j = a
      · subst j
        exact ⟨fun hp => (h hp).elim, fun hlt => by omega⟩
      · exact hcut j (by omega)

private theorem sum_positive_of_cutoff (v : ℕ → ℚ) (P : ℕ → Prop) [DecidablePred P]
    {a c : ℕ} (hc : c ≤ a) (hcut : ∀ j < a, P j ↔ j < c)
    (hpos : ∀ j < a, P j → 0 ≤ v j) (hneg : ∀ j < a, ¬P j → v j ≤ 0) :
    (∑ j ∈ range c, v j) = ∑ j ∈ range a, max 0 (v j) := by
  have heq : (range a).filter P = range c := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · exact fun ⟨hj, hp⟩ => (hcut j hj).mp hp
    · intro hj
      have hja : j < a := by omega
      exact ⟨hja, (hcut j hja).mpr hj⟩
  rw [← heq, sum_filter]
  apply sum_congr rfl
  intro j hj
  have hja := mem_range.mp hj
  by_cases hp : P j
  · simp [hp, max_eq_right (hpos j hja hp)]
  · simp [hp, max_eq_left (hneg j hja hp)]

private theorem cutoff_support (n alpha beta H : ℚ) (a b u : ℕ)
    (hb : b ≤ a) (hu : u ≤ a)
    (hbcut : ∀ j < a, 0 ≤ lowerTerm n alpha a H j ↔ j < b)
    (hucut : ∀ j < a, 0 < upperTerm n beta a H j ↔ j < u) :
    support n alpha beta a H b u = excess n alpha beta a H := by
  rw [support_eq_sum, excess,
    sum_positive_of_cutoff _ _ hu hucut (fun _ _ h => h.le) (fun _ _ h => le_of_not_gt h),
    sum_positive_of_cutoff _ _ hb hbcut (fun _ _ h => h) (fun _ _ h => (lt_of_not_ge h).le)]

theorem q_monotone (ep : ℚ) (hep : 0 ≤ ep) : Monotone (fun j : ℕ => q ep j) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [Nat.cast_succ]
  unfold q
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg _
  linarith

theorem g_monotone (n : ℚ) (m : ℕ) (hn : 2 * (m : ℚ) ≤ n) :
    ∀ i j : ℕ, i ≤ j → j ≤ m → g n i ≤ g n j := by
  intro i j hij hj
  by_cases he : i = j
  · simp [he]
  have hi' : (i : ℚ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hj' : (j : ℚ) ≤ m := by exact_mod_cast hj
  have h := mul_nonneg (show 0 ≤ (j : ℚ) - i by linarith)
    (show 0 ≤ n - (i : ℚ) - j - 1 by linarith)
  unfold g
  linarith

theorem reverse_height (n beta H : ℚ) {a j z : ℕ}
    (hz : j + z + 1 = a) :
    upperTerm n beta a H j =
      H + ((z : ℚ) + 1) * (n - 2 * a + z) - beta := by
  have h : (a : ℚ) = j + z + 1 := by exact_mod_cast hz.symm
  unfold upperTerm g
  rw [h]
  ring

private theorem exists_cutoffs (n alpha beta H : ℚ) (a : ℕ)
    (hn : 2 * (a : ℚ) ≤ n) (hab : alpha ≤ beta) :
    ∃ b u : ℕ, b + u ≤ a ∧
      (∀ j < a, 0 ≤ lowerTerm n alpha a H j ↔ j < b) ∧
      (∀ j < a, 0 < upperTerm n beta a H j ↔ j < u) := by
  obtain ⟨b, hb, hbc⟩ := prefix_of_downset (fun j => 0 ≤ lowerTerm n alpha a H j) a (by
    intro i j hij _ h
    have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg _
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg _
    have hij' : (i : ℚ) ≤ j := by exact_mod_cast hij
    have hd := mul_nonneg (show 0 ≤ (j : ℚ) - i by linarith)
      (show 0 ≤ n - 2 * (a : ℚ) + i + j + 1 by linarith)
    unfold lowerTerm at h ⊢
    linarith)
  obtain ⟨u, hu, huc⟩ := prefix_of_downset (fun j => 0 < upperTerm n beta a H j) a (by
    intro i j hij hj h
    have hmono := g_monotone n a hn i j hij (Nat.le_of_lt hj)
    unfold upperTerm at h ⊢
    linarith)
  refine ⟨b, u, ?_, hbc, huc⟩
  by_contra! h
  have hbpos : 0 < b := by omega
  have hbl : b - 1 < a := by omega
  have hul : a - b < a := by omega
  have hu' : a - b < u := by omega
  have hlh := (hbc _ hbl).mpr (show b - 1 < b by omega)
  have huh := (huc _ hul).mpr hu'
  rw [reverse_height n beta H (show a - b + (b - 1) + 1 = a by omega)] at huh
  unfold lowerTerm at hlh
  linarith

private theorem cutoff_count_bounds (ep kap H : ℚ) (r M a d b u : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (had : a + d = r + M) (hH : H ≤ q ep d)
    (hb : b ≤ a) (hu : u ≤ a)
    (hbcut : ∀ j < a,
      0 ≤ lowerTerm (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) a H j ↔ j < b)
    (hucut : ∀ j < a,
      0 < upperTerm (2 * ((r : ℚ) + M) + ep) (M * (M + ep - kap)) a H j ↔ j < u) :
    r ≤ d + b ∧ u ≤ r := by
  have had' : (a : ℚ) + d = r + M := by exact_mod_cast had
  have har : (a : ℚ) = r + M - d := by linarith
  constructor
  · by_contra! h
    have hba : b < a := by omega
    have hj : d + b + 1 ≤ r := by omega
    have hmon := q_monotone ep hep0 hj
    push_cast at hmon
    have hqr : q ep r ≤ (r : ℚ) * (r + kap) := by
      have hp := mul_nonneg (Nat.cast_nonneg (α := ℚ) r)
        (show 0 ≤ 1 + kap - ep by linarith)
      unfold q
      linarith
    have hbval : 0 ≤
        lowerTerm (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) a H b := by
      unfold lowerTerm
      rw [har]
      unfold q at hmon hH hqr
      linarith
    exact (Nat.lt_irrefl b) ((hbcut b hba).mp hbval)
  · by_contra! h
    have hra : r < a := by omega
    have huval := (hucut r hra).mpr h
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℚ) M) (sub_nonneg.mpr hkap1)
    unfold upperTerm g at huval
    rw [har] at huval
    unfold q at hH
    linarith

theorem root_excess (ep kap : ℚ) (r M a d : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (had : a + d = r + M) (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap)) :
    excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a 0 ≤ 0 := by
  set n : ℚ := 2 * ((r : ℚ) + M) + ep
  set alpha : ℚ := (r : ℚ) * (r + kap)
  set beta : ℚ := (M : ℚ) * (M + ep - kap)
  have had' : (a : ℚ) + d = r + M := by exact_mod_cast had
  have hn : 2 * (a : ℚ) ≤ n := by
    have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg _
    unfold n
    linarith
  obtain ⟨b, u, hbu, hbcut, hucut⟩ := exists_cutoffs n alpha beta 0 a hn hab
  have hb : b ≤ a := by omega
  have hu : u ≤ a := by omega
  have hq : 0 ≤ q ep d := by
    simpa [q] using (q_monotone ep hep0 (Nat.zero_le d))
  obtain ⟨hl, hh⟩ :=
    cutoff_count_bounds ep kap 0 r M a d b u hep0 hep1 hkap0 hkap1 had hq hb hu hbcut hucut
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hh
  have hx' : ((d : ℚ) + b) = r + x := by exact_mod_cast hx
  have hy' : (r : ℚ) = u + y := by exact_mod_cast hy
  have hr := rootSupport ep kap r M d x y hep0 hkap0 hkap1
    (show x ≤ M by omega) (show y ≤ r by omega)
  rw [← cutoff_support n alpha beta 0 a b u hb hu hbcut hucut]
  change support (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a 0 b u ≤ 0
  rw [support_reindex ep kap r M a d b u 0 x y (by linarith) (by linarith) (by linarith), sub_zero]
  simpa only [Nat.cast_add] using hr

theorem adjacent_excess (ep kap H : ℚ) (r M a d : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (_ha : 1 ≤ a) (hd : 1 ≤ d) (had : a + d = r + M)
    (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap))
    (hH0 : 0 ≤ H) (hH : H ≤ q ep ((d : ℚ) - 1)) :
    ((a : ℚ) + 1) * max 0 (excess (2 * ((r : ℚ) + M) + ep)
      (r * (r + kap)) (M * (M + ep - kap)) a H) ≤
    (a : ℚ) * max 0 (excess (2 * ((r : ℚ) + M) + ep)
      (r * (r + kap)) (M * (M + ep - kap)) (a + 1) H) := by
  set n : ℚ := 2 * ((r : ℚ) + M) + ep
  set alpha : ℚ := (r : ℚ) * (r + kap)
  set beta : ℚ := (M : ℚ) * (M + ep - kap)
  have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg _
  set E := excess n alpha beta a H
  set E' := excess n alpha beta (a + 1) H
  by_cases hE : E ≤ 0
  · rw [max_eq_left hE, mul_zero]
    exact mul_nonneg ha0 (le_max_left _ _)
  have hEpos : 0 < E := lt_of_not_ge hE
  rw [max_eq_right hEpos.le]
  have had' : (a : ℚ) + d = r + M := by exact_mod_cast had
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hn : 2 * (a : ℚ) ≤ n := by unfold n; linarith
  have hH' : H ≤ q ep d := by
    have hh : 0 ≤ 2 * (d : ℚ) + ep - 2 := by linarith
    unfold q at hH ⊢
    linarith
  obtain ⟨b, u, hbu, hbcut, hucut⟩ := exists_cutoffs n alpha beta H a hn hab
  have hb : b ≤ a := by omega
  have hu : u ≤ a := by omega
  have heq : support n alpha beta a H b u = E := cutoff_support n alpha beta H a b u hb hu hbcut hucut
  have hzero : support n alpha beta a 0 b u ≤ 0 :=
    (support_le_excess n alpha beta 0 hb hu).trans
      (root_excess ep kap r M a d hep0 hep1 hkap0 hkap1 had hab)
  have hbalance : b < u := by
    have hf := affine_support n alpha beta a H b u
    rw [heq] at hf
    by_contra! h
    have h' : (u : ℚ) ≤ b := by exact_mod_cast h
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hH0
    linarith
  rcases Nat.exists_eq_add_of_le (Nat.le_of_lt hbalance) with ⟨ell, hell⟩
  have hell0 : 1 ≤ ell := by omega
  obtain ⟨hl, hh⟩ :=
    cutoff_count_bounds ep kap H r M a d b u hep0 hep1 hkap0 hkap1 had hH' hb hu hbcut hucut
  have helld : ell ≤ d := by omega
  have hnew0 := support_le_excess n alpha beta H (show b ≤ a + 1 by omega) (show u ≤ a + 1 by omega)
  have hnew1 := support_le_excess n alpha beta H (show b + 1 ≤ a + 1 by omega) (show u ≤ a + 1 by omega)
  have hnew2 := support_le_excess n alpha beta H (show b ≤ a + 1 by omega) (show u + 1 ≤ a + 1 by omega)
  push_cast at hnew0 hnew1 hnew2
  have hell' : (u : ℚ) = b + ell := by exact_mod_cast hell
  have hgoal : ((a : ℚ) + 1) * support n alpha beta a H b u ≤ (a : ℚ) * E' := by
    by_cases he : ell = d
    · have hda : (d : ℚ) ≤ a := by exact_mod_cast (show d ≤ a by omega)
      have hh : (u : ℚ) - b = d := by subst ell; linarith
      exact adjacent_boundary ep d a n alpha beta H b u E' hep0 hep1 hd' hda hH
        (by unfold n; linarith) hh hzero hnew1
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show ell + 1 ≤ d by omega)
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hbu
      have ht' : (d : ℚ) = ell + 1 + t := by exact_mod_cast ht
      have hz' : (a : ℚ) = b + u + z := by exact_mod_cast hz
      have hell1 : (1 : ℚ) ≤ ell := by exact_mod_cast hell0
      rw [hell'] at hnew0 hnew1 hnew2 ⊢
      exact adjacent_strict alpha beta H ep b ell t z E' hep0 (Nat.cast_nonneg _) hell1
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) a (by linarith) n
        (by unfold n; linarith) hnew0 hnew1 hnew2
  rw [heq] at hgoal
  exact hgoal.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha0)

end D5.S3.Combinatorics.Graph.Distances.Transmission
