/- GID: D5/S3/Quantum/QPECircularTailMaximum
   generality: G
   mirror-B: D5/B/S3/Quantum/QPECircularTailMaximum
   mirror-E: none(waiver:analytic-finite-register-proof)
   anchors: [mathlib/module/Mathlib.Topology.Order.IntermediateValue]
   utility: none
   digest: Exact phase maxima for the inclusive circular QPE tail across radius bands. -/
import D5.S3.Quantum.QPEFixedTailMonotonicity
import Mathlib.Topology.Order.IntermediateValue
/-! The inclusive radius selects the strictly closer prefix of the ordered grid. -/

noncomputable section
open Set
open scoped BigOperators
namespace QuantumPhaseEstimationGeneral

private lemma count_initial {Q N : ℕ} (hN : N ≤ Q) (p : Fin Q → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ i.val < N) :
    (Finset.univ.filter p).card = N := by
  by_cases h : N < Q
  · have hs : Finset.univ.filter p = Finset.Iio (⟨N, h⟩ : Fin Q) := by
      ext i
      simpa [Fin.lt_def] using hp i
    rw [hs, Fin.card_Iio]
  · have he : N = Q := by omega
    have hs : Finset.univ.filter p = Finset.univ := by
      ext i
      simp [hp, he]
    simp [hs, he]

private lemma folded_mem (Q : ℕ) (θ : ℝ) :
    foldedOffset Q θ ∈ Icc 0 (1 / 2) :=
  ⟨norm_nonneg _, by simpa [foldedOffset] using
    (AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero
      (x := (((Q : ℝ) * θ : ℝ) : UnitAddCircle)))⟩

private lemma realizes_fold {Q : ℕ} (hQ : 0 < Q) {a : ℝ} (ha : a ∈ Icc 0 (1 / 2)) :
    foldedOffset Q (a / Q) = a := by
  have h : (Q : ℝ) ≠ 0 := by positivity
  rw [foldedOffset, mul_div_cancel₀ _ h,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2, abs_of_nonneg ha.1]
  simpa [abs_of_nonneg ha.1] using ha.2

private lemma radius_count_middle {M m : ℕ} (hm : m < M) {a s : ℝ}
    (ha : a ∈ Icc 0 (1 / 2)) (hs : s ∈ Ico 0 1)
    (ha₀ : 0 < a) :
    (Finset.univ.filter (fun i : Fin (2 * M) => evenGridDistance M a i < (m : ℝ) + s)).card =
      if s ≤ 1 / 2 then (if a < s then 2 * m + 1 else 2 * m)
      else (if a ≤ 1 - s then 2 * m + 1 else 2 * m + 2) := by
  obtain ⟨_, ha₁⟩ := ha
  obtain ⟨hs₀, hs₁⟩ := hs
  have hodd (i : Fin (2 * M)) (hi : i.val % 2 = 1) :
      evenGridDistance M a i < (m : ℝ) + s ↔
        (i.val + 1) / 2 ≤ m ∨ ((i.val + 1) / 2 = m + 1 ∧ 1 - s < a) := by
    rw [evenGridDistance, ite_eq_left hi]
    let j := (i.val + 1) / 2
    change (j : ℝ) - a < (m : ℝ) + s ↔ j ≤ m ∨ (j = m + 1 ∧ _)
    rcases lt_trichotomy j (m + 1) with h | h | h
    · have hh : (j : ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
      simp [show j ≤ m by omega, show (j : ℝ) - a < ↑m + s by linarith]
    · rw [h]
      push_cast
      have hn : ¬m + 1 ≤ m := by omega
      simp only [hn, false_or, true_and]
      constructor <;> intro h' <;> linarith
    · have hh : (m : ℝ) + 2 ≤ j := by exact_mod_cast (show m + 2 ≤ j by omega)
      simp [show ¬j ≤ m by omega, h.ne', show ¬(j : ℝ) - a < ↑m + s by linarith]
  have heven (i : Fin (2 * M)) (hi : i.val % 2 ≠ 1) :
      evenGridDistance M a i < (m : ℝ) + s ↔
        i.val / 2 < m ∨ (i.val / 2 = m ∧ a < s) := by
    rw [evenGridDistance, ite_eq_right hi]
    let j := i.val / 2
    change (j : ℝ) + a < (m : ℝ) + s ↔ j < m ∨ (j = m ∧ _)
    rcases lt_trichotomy j m with h | h | h
    · have hh : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
      simp [h, show (j : ℝ) + a < ↑m + s by linarith]
    · rw [h]
      simp only [lt_self_iff_false, true_and, false_or]
      constructor <;> intro h' <;> linarith
    · have hh : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
      simp [h.not_gt, h.ne', show ¬(j : ℝ) + a < ↑m + s by linarith]
  split_ifs with hs₂ h h
  · apply count_initial (by omega)
    intro i
    by_cases hi : i.val % 2 = 1
    · rw [hodd i hi]
      have : ¬1 - s < a := by linarith
      simp only [this, and_false, or_false]
      omega
    · rw [heven i hi]
      simp only [h, and_true]
      omega
  · apply count_initial (by omega)
    intro i
    by_cases hi : i.val % 2 = 1
    · rw [hodd i hi]
      have : ¬1 - s < a := by linarith
      simp only [this, and_false, or_false]
      omega
    · rw [heven i hi]
      simp only [h, and_false, or_false]
      omega
  · apply count_initial (by omega)
    intro i
    by_cases hi : i.val % 2 = 1
    · rw [hodd i hi]
      simp only [h.not_gt, and_false, or_false]
      omega
    · rw [heven i hi]
      have : a < s := by linarith
      simp only [this, and_true]
      omega
  · apply count_initial (by omega)
    intro i
    by_cases hi : i.val % 2 = 1
    · rw [hodd i hi]
      simp only [lt_of_not_ge h, and_true]
      omega
    · rw [heven i hi]
      have : a < s := by linarith
      simp only [this, and_true]
      omega

private lemma fixedTail_antitone (M : ℕ) (a : ℝ) : Antitone (fun N => evenGridFixedTail M N a) := by
  intro L N hLN
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLN.trans (Finset.mem_filter.mp hi).2⟩
  · exact fun i _ _ => sq_nonneg _

private lemma fixedTail_empty {M N : ℕ} (hN : 2 * M ≤ N) (a : ℝ) :
    evenGridFixedTail M N a = 0 := by
  unfold evenGridFixedTail
  apply Finset.sum_eq_zero
  intro i hi
  have hiN := (Finset.mem_filter.mp hi).2
  exact (i.isLt.not_ge (hN.trans hiN)).elim

private lemma fixedTail_center (n : ℕ) {N : ℕ} (hN : 0 < N) :
    evenGridFixedTail (2 ^ n) N 0 = 0 := by
  rw [evenGridFixedTail_eq_kernel n N (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2))]
  apply Finset.sum_eq_zero
  intro i hi
  have h : 0 < i.val := hN.trans_le (Finset.mem_filter.mp hi).2
  have hd : 0 < evenGridDistance (2 ^ n) 0 i := by
    unfold evenGridDistance
    split_ifs <;> simp only [sub_zero, add_zero, Nat.cast_pos] <;> omega
  have hQ : (0 : ℝ) < ↑(2 * 2 ^ n : ℕ) := by positivity
  simp [hd.ne']

private lemma tail_at_center (n : ℕ) (θ ε : ℝ) (ha : foldedOffset (2 * 2 ^ n) θ = 0)
    (hε : 0 < ε) : circularTail (n + 1) θ ε = 0 := by
  rw [circularTail_eq_evenGridFixedTail]
  rw [ha]
  apply fixedTail_center
  apply Finset.card_pos.mpr
  refine ⟨⟨0, by positivity⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hr : 0 < (↑(2 * 2 ^ n : ℕ) : ℝ) * ε := by positivity
  simpa [evenGridDistance] using hr

private lemma tail_value_middle (n m : ℕ) {θ ε s : ℝ} (hm : m < 2 ^ n)
    (hs : s ∈ Ico 0 1) (hr : (↑(2 * 2 ^ n : ℕ) : ℝ) * ε = (m : ℝ) + s)
    (ha₀ : 0 < foldedOffset (2 * 2 ^ n) θ) :
    let a := foldedOffset (2 * 2 ^ n) θ
    let N := if s ≤ 1 / 2 then (if a < s then 2 * m + 1 else 2 * m)
      else (if a ≤ 1 - s then 2 * m + 1 else 2 * m + 2)
    circularTail (n + 1) θ ε = evenGridFixedTail (2 ^ n) N a := by
  dsimp only
  rw [circularTail_eq_evenGridFixedTail, hr, radius_count_middle hm (folded_mem _ _) hs ha₀]

private lemma tail_radius_pos (n m : ℕ) {ε s : ℝ}
    (hr : (↑(2 * 2 ^ n : ℕ) : ℝ) * ε = (m : ℝ) + s) (hr₀ : 1 / 2 < (m : ℝ) + s) :
    0 < ε := by
  have h : 0 < (↑(2 * 2 ^ n : ℕ) : ℝ) := by positivity
  exact (mul_pos_iff_of_pos_left h).mp (by linarith)

private lemma fixedTail_pos (n N : ℕ) (hN : 0 < N) (hQ : N < 2 * 2 ^ n)
    {a : ℝ} (ha : a ∈ Icc 0 (1 / 2)) (ha₀ : 0 < a) :
    0 < evenGridFixedTail (2 ^ n) N a := by
  have hh := (evenGridFixedTail_strictMonoOn_and_continuousOn n N hN hQ).1
    (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)) ha ha₀
  rwa [fixedTail_center n hN] at hh

/-- The midpoint is the unique maximizing folded offset in the lower half of an
integer radius band above the unit-mass regime. -/
theorem circularTail_midpoint_maximum (n m : ℕ) (θ ε s : ℝ) (hm : m < 2 ^ n)
    (hs : s ∈ Icc 0 (1 / 2)) (hr₀ : 1 / 2 < (m : ℝ) + s)
    (hr : (↑(2 * 2 ^ n : ℕ) : ℝ) * ε = (m : ℝ) + s) :
    circularTail (n + 1) θ ε ≤ evenGridFixedTail (2 ^ n) (2 * m) (1 / 2) ∧
      (circularTail (n + 1) θ ε = evenGridFixedTail (2 ^ n) (2 * m) (1 / 2) ↔
        foldedOffset (2 * 2 ^ n) θ = 1 / 2) := by
  let a := foldedOffset (2 * 2 ^ n) θ
  have ha : a ∈ Icc 0 (1 / 2) := folded_mem _ _
  have hmid : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have hm₀ : 0 < 2 * m := by
    by_contra! h
    have he : m = 0 := by omega
    subst m
    norm_num at hr₀
    exact hr₀.not_ge hs.2
  have hM : 2 * m < 2 * 2 ^ n := by omega
  have hε := tail_radius_pos n m hr hr₀
  have hp := fixedTail_pos n (2 * m) hm₀ hM hmid (by norm_num)
  by_cases he : a = 1 / 2
  · have h := tail_value_middle n m hm ⟨hs.1, by linarith [hs.2]⟩ hr
      (show 0 < a by rw [he]; norm_num)
    dsimp only at h
    simp only [a] at he
    rw [he, ite_eq_left hs.2, ite_eq_right (not_lt.mpr hs.2)] at h
    simp [h, he]
  · have hlt : a < 1 / 2 := lt_of_le_of_ne ha.2 he
    have h := (evenGridFixedTail_strictMonoOn_and_continuousOn n _ hm₀ hM).1 ha hmid hlt
    have hstrict : circularTail (n + 1) θ ε < evenGridFixedTail (2 ^ n) (2 * m) (1 / 2) := by
      rcases ha.1.eq_or_lt with hzero | hpos
      · rw [tail_at_center n θ ε hzero.symm hε]
        exact hp
      · rw [tail_value_middle n m hm ⟨hs.1, by linarith [hs.2]⟩ hr hpos, ite_eq_left hs.2]
        apply lt_of_le_of_lt _ h
        apply fixedTail_antitone
        split_ifs <;> omega
    exact ⟨hstrict.le, iff_of_false hstrict.ne he⟩

/-- In the upper half of an integer radius band, the inclusive tail is maximized
at the radius boundary, at the midpoint, or at both if their values agree. -/
theorem circularTail_boundary_or_midpoint_maximum (n m : ℕ) (θ ε s : ℝ) (hm : m < 2 ^ n)
    (hs : s ∈ Ioo (1 / 2) 1)
    (hr : (↑(2 * 2 ^ n : ℕ) : ℝ) * ε = (m : ℝ) + s) :
    let a := foldedOffset (2 * 2 ^ n) θ
    let L := evenGridFixedTail (2 ^ n) (2 * m + 1) (1 - s)
    let U := evenGridFixedTail (2 ^ n) (2 * m + 2) (1 / 2)
    circularTail (n + 1) θ ε ≤ max L U ∧
      (circularTail (n + 1) θ ε = max L U ↔
        (a = 1 - s ∧ U ≤ L) ∨ (a = 1 / 2 ∧ L ≤ U)) := by
  dsimp only
  let a := foldedOffset (2 * 2 ^ n) θ
  let L := evenGridFixedTail (2 ^ n) (2 * m + 1) (1 - s)
  let U := evenGridFixedTail (2 ^ n) (2 * m + 2) (1 / 2)
  change circularTail (n + 1) θ ε ≤ max L U ∧
    (circularTail (n + 1) θ ε = max L U ↔
      (a = 1 - s ∧ U ≤ L) ∨ (a = 1 / 2 ∧ L ≤ U))
  have ha : a ∈ Icc 0 (1 / 2) := folded_mem _ _
  have hb : (1 - s : ℝ) ∈ Icc 0 (1 / 2) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hbl : 0 < 1 - s := by linarith [hs.2]
  have hbu : 1 - s < 1 / 2 := by linarith [hs.1]
  have hmid : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have hL : 0 < L := fixedTail_pos n _ (by omega) (by omega) hb hbl
  rcases ha.1.eq_or_lt with hz | hp
  · have hε := tail_radius_pos n m hr (by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1])
    rw [tail_at_center n θ ε hz.symm hε]
    have hm := hL.trans_le (le_max_left L U)
    exact ⟨hm.le, iff_of_false hm.ne (by
      rw [← hz]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith)⟩
  have he := tail_value_middle n m hm ⟨by linarith [hs.1], hs.2⟩ hr hp
  dsimp only at he
  change circularTail (n + 1) θ ε = evenGridFixedTail (2 ^ n) _ a at he
  by_cases hb' : a ≤ 1 - s
  · rw [ite_eq_right hs.1.not_ge, ite_eq_left hb'] at he
    rw [he]
    rcases hb'.eq_or_lt with hEq | hLt
    · change a = 1 - s at hEq
      rw [hEq]
      change L ≤ max L U ∧ (L = max L U ↔ _)
      exact ⟨le_max_left L U, by
        simpa only [hbu.ne, true_and, false_and, or_false] using
          (eq_comm.trans max_eq_left_iff : L = max L U ↔ U ≤ L)⟩
    · have h' := (evenGridFixedTail_strictMonoOn_and_continuousOn n (2 * m + 1)
        (by omega) (by omega)).1 ha hb hLt
      have hlt := h'.trans_le (le_max_left L U)
      exact ⟨hlt.le, iff_of_false hlt.ne (by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hLt.ne h
        · exact (hLt.trans hbu).ne h)⟩
  · rw [ite_eq_right hs.1.not_ge, ite_eq_right hb'] at he
    rw [he]
    have hba := lt_of_not_ge hb'
    have hne : a ≠ 1 - s := hba.ne'
    by_cases hQ : 2 * m + 2 < 2 * 2 ^ n
    · rcases ha.2.eq_or_lt with hEq | hLt
      · rw [hEq]
        change U ≤ max L U ∧ (U = max L U ↔ _)
        exact ⟨le_max_right L U, by
          simpa only [hbu.ne', true_and, false_and, false_or] using
            (eq_comm.trans max_eq_right_iff : U = max L U ↔ L ≤ U)⟩
      · have h' := (evenGridFixedTail_strictMonoOn_and_continuousOn n (2 * m + 2)
          (by omega) hQ).1 ha hmid hLt
        have hlt := h'.trans_le (le_max_right L U)
        exact ⟨hlt.le, iff_of_false hlt.ne (by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hne h
          · exact hLt.ne h)⟩
    · have hEnd : 2 * 2 ^ n ≤ 2 * m + 2 := by omega
      rw [fixedTail_empty hEnd]
      have hU : U = 0 := fixedTail_empty hEnd _
      have hp' := hL.trans_le (le_max_left L U)
      exact ⟨hp'.le, iff_of_false hp'.ne (by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hne h
        · exact hL.not_ge (h.trans_eq hU))⟩


private lemma fixedTail_succ_midpoint_lt (n N : ℕ) (hQ : N < 2 * 2 ^ n) :
    evenGridFixedTail (2 ^ n) (N + 1) (1 / 2) < evenGridFixedTail (2 ^ n) N (1 / 2) := by
  let i : Fin (2 * 2 ^ n) := ⟨N, hQ⟩
  let w := fun j : Fin (2 * 2 ^ n) =>
    probability (2 * 2 ^ n) ((1 / 2) / (↑(2 * 2 ^ n : ℕ) : ℝ)) (evenGridOrder (2 ^ n) j)
  have hf : Finset.univ.filter (fun j : Fin (2 * 2 ^ n) => N ≤ j.val) =
      insert i (Finset.univ.filter (fun j => N + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
    omega
  have hw : 0 < w i := by
    let Q := 2 * 2 ^ n
    have hQ₀ : 0 < Q := by positivity
    have hphase : foldedOffset Q ((1 / 2) / (Q : ℝ)) = 1 / 2 :=
      realizes_fold hQ₀ (by norm_num)
    have hk (j : Fin (2 ^ (n + 1))) :=
      probability_circular_kernel (n + 1) ((1 / 2) / (Q : ℝ)) j
    have hpow : 2 ^ (n + 1) = Q := pow_succ' 2 n
    rw [hpow] at hk
    change 0 < probability Q ((1 / 2) / (Q : ℝ)) (evenGridOrder (2 ^ n) i)
    rw [hk, hphase, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    split_ifs with hd
    · norm_num
    · have hbound : circularDistance Q ((1 / 2) / (Q : ℝ)) (evenGridOrder (2 ^ n) i) ≤ 1 / 2 := by
        unfold circularDistance
        simpa using (AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero
          (x := ↑((1 / 2 : ℝ) / Q - ((evenGridOrder (2 ^ n) i).val : ℝ) / Q)))
      have hpos : 0 < circularDistance Q ((1 / 2) / (Q : ℝ)) (evenGridOrder (2 ^ n) i) :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hs : 0 < Real.sin (Real.pi *
          circularDistance Q ((1 / 2) / (Q : ℝ)) (evenGridOrder (2 ^ n) i)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by
          linarith [mul_le_mul_of_nonneg_left hbound Real.pi_pos.le, Real.pi_pos])
      exact pow_pos (div_pos one_pos (mul_pos (by positivity) hs)) _
  change (∑ j ∈ Finset.univ.filter (fun j => N + 1 ≤ j.val), w j) <
    ∑ j ∈ Finset.univ.filter (fun j => N ≤ j.val), w j
  rw [hf, Finset.sum_insert (by simp [i])]
  linarith

/-- When the midpoint tail is nonempty, exactly one positive boundary offset
has the same mass as the midpoint. -/
theorem evenGridFixedTail_unique_radius_switch (n m : ℕ) (hm : 2 * m + 2 < 2 * 2 ^ n) :
    ∃! b : ℝ, b ∈ Ioo 0 (1 / 2) ∧
      evenGridFixedTail (2 ^ n) (2 * m + 1) b = evenGridFixedTail (2 ^ n) (2 * m + 2) (1 / 2) := by
  let f := evenGridFixedTail (2 ^ n) (2 * m + 1)
  let U := evenGridFixedTail (2 ^ n) (2 * m + 2) (1 / 2)
  have hmid : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have h := evenGridFixedTail_strictMonoOn_and_continuousOn n (2 * m + 1) (by omega) (by omega)
  have hl : f 0 < U := by
    change evenGridFixedTail (2 ^ n) (2 * m + 1) 0 < U
    rw [fixedTail_center n (by omega)]
    exact fixedTail_pos n _ (by omega) hm hmid (by norm_num)
  have hu : U < f (1 / 2) := fixedTail_succ_midpoint_lt n (2 * m + 1) (by omega)
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) h.2
    (show U ∈ Icc (f 0) (f (1 / 2)) from ⟨hl.le, hu.le⟩)
  have hb' : b ∈ Ioo 0 (1 / 2) :=
    ⟨lt_of_le_of_ne hb.1 (fun h => hl.ne (h ▸ he)),
      lt_of_le_of_ne hb.2 (fun h => hu.ne (h ▸ he).symm)⟩
  exact ⟨b, ⟨hb', he⟩, fun c hc => h.1.injOn (Ioo_subset_Icc_self hc.1) hb (hc.2.trans he.symm)⟩

/-- The one-label grid has unit mass exactly when its label enters the bad event. -/
private theorem circularTail_one_label (θ ε : ℝ) :
    circularTail 0 θ ε = if ε ≤ foldedOffset 1 θ then 1 else 0 := by
  split_ifs with h
  · exact (circularTail_eq_one_iff 0 θ ε).2 (by simpa using h)
  · change (∑ j ∈ Finset.univ.filter (fun j : Fin 1 => ε ≤ circularDistance 1 θ j),
      probability 1 θ j) = 0
    rw [Finset.sum_filter, Fin.sum_univ_one]
    have h' : ¬ ε ≤ circularDistance 1 θ (0 : Fin 1) := by
      simpa [circularDistance, foldedOffset] using h
    simp [h']

/-- The inclusive antipodal radius has zero Fourier tail on a positive even grid. -/
private theorem circularTail_even_large_radius (n : ℕ) (θ ε : ℝ) (hε : 1 / 2 ≤ ε) :
    circularTail (n + 1) θ ε = 0 := by
  let M := 2 ^ n
  let Q := 2 * M
  let a := foldedOffset Q θ
  have ha := folded_mem Q θ
  have h₁ : 0 < M := by dsimp [M]; positivity
  have hr : (M : ℝ) ≤ (Q : ℝ) * ε := by
    have h := mul_le_mul_of_nonneg_left hε (show (0 : ℝ) ≤ ↑Q by positivity)
    change (↑(2 * M : ℕ) : ℝ) * (1 / 2) ≤ ↑(2 * M : ℕ) * ε at h
    push_cast at h
    simpa [Q, Nat.cast_mul] using (show (M : ℝ) ≤ 2 * M * ε by linarith)
  rcases ha.1.eq_or_lt with h₀ | hp
  · exact tail_at_center n θ ε h₀.symm (by linarith)
  rw [circularTail_eq_evenGridFixedTail]
  have hgood (i : Fin Q) : evenGridDistance M a i < (Q : ℝ) * ε := by
    apply lt_of_lt_of_le _ hr
    have hi : i.val < 2 * M := i.isLt
    unfold evenGridDistance
    split_ifs with ho
    · have h : (↑((i.val + 1) / 2) : ℝ) ≤ M := by exact_mod_cast (show (i.val + 1) / 2 ≤ M by omega)
      linarith
    · have h : (↑(i.val / 2) : ℝ) + 1 ≤ M := by exact_mod_cast (show i.val / 2 + 1 ≤ M by omega)
      linarith [ha.2]
  have hc := count_initial (N := Q) le_rfl (fun i : Fin Q => evenGridDistance M a i < (Q : ℝ) * ε)
    (fun i => iff_of_true (hgood i) i.isLt)
  change evenGridFixedTail M _ a = _
  rw [hc]
  exact fixedTail_empty (by omega : 2 * M ≤ Q) a

/-- At radius at least one half, only the singleton grid at the antipodal
phase and exact endpoint has nonzero tail. -/
theorem circularTail_large_radius (n : ℕ) (θ ε : ℝ) (hε : 1 / 2 ≤ ε) :
    circularTail n θ ε =
      if n = 0 ∧ ε = 1 / 2 ∧ foldedOffset 1 θ = 1 / 2 then 1 else 0 := by
  cases n with
  | zero =>
    rw [circularTail_one_label]
    have ha := (folded_mem 1 θ).2
    have he : ε ≤ foldedOffset 1 θ ↔ ε = 1 / 2 ∧ foldedOffset 1 θ = 1 / 2 := by
      constructor
      · intro h
        exact ⟨le_antisymm (h.trans ha) hε, le_antisymm ha (hε.trans h)⟩
      · rintro ⟨h, h'⟩
        rw [h, h']
    simp only [true_and, he]
  | succ n =>
    rw [circularTail_even_large_radius n θ ε hε]
    simp

end QuantumPhaseEstimationGeneral
