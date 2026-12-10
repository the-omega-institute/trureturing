/- GID: D5/S3/Geometry/Rotations/TwoAxisUniformRotation
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/TwoAxisUniformRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality]
   utility: none
   digest: Exact alternating schedules and sharp uniform length for two rotation circles. -/

import D5.S3.Geometry.Rotations.TwoAxisPaidRotation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Exact operator products for prescribed alternating schedules and the uniform word length. -/

noncomputable section

open Real Set InnerProductGeometry
open scoped InnerProductSpace

namespace D5.S3.Geometry.Rotations.TwoAxisUniformRotation

open D5.S3.Geometry.TwoAxisFiniteRotation
open D5.S3.Geometry.Rotations.AxisWordLatitude
open D5.S3.Geometry.Rotations.TwoAxisPaidRotation (IsLabeledAxisWord)

/-- Operator products for a chronological list of axis slots. The first slot
acts rightmost, and each slot permits the identity. -/
def Achieves : List Space → Orthogonal → Prop
  | [], R => R = 1
  | a :: rest, R => ∃ U ∈ axisCircle a, ∃ P, Achieves rest P ∧ P * U = R

/-- The schedule with first axis `a` and exactly `n` changes of axis. -/
def alternatingAxes (a b : Space) : ℕ → List Space
  | 0 => [a]
  | n + 1 => a :: alternatingAxes b a n

private theorem alternating_links (a b x : Space) (n : ℕ) :
    links x (alternatingAxes a b n) = angle x a :: List.replicate n (angle a b) := by
  induction n generalizing a b x with
  | zero => rfl
  | succ n ih =>
    rw [alternatingAxes, links, ih b a a, angle_comm b a, List.replicate_succ]

private theorem alternating_last (a b fallback : Space) (n : ℕ) :
    (alternatingAxes a b n).getLastD fallback = if Even n then a else b := by
  induction n generalizing a b fallback with
  | zero => simp [alternatingAxes]
  | succ n ih =>
    rw [alternatingAxes, List.getLastD_cons, ih]
    by_cases h : Even n <;> simp [Nat.even_add_one, h]

private theorem alternating_unit {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) : ∀ c ∈ alternatingAxes a b n, ‖c‖ = 1 := by
  induction n generalizing a b with
  | zero => simpa [alternatingAxes] using ha
  | succ n ih =>
    simp only [alternatingAxes, List.mem_cons]
    rintro c (rfl | hc)
    · exact ha
    · exact ih hb ha c hc

private theorem foldedBand_replicate {d : ℝ} (hd : 0 ≤ d) (hπ : d ≤ π / 2)
    (n : ℕ) :
    foldedBand (0 :: List.replicate (n + 1) d) =
      (max 0 (2 * d - (n + 1 : ℕ) * d), min π ((n + 1 : ℕ) * d)) := by
  have hmax (j : ℕ) : (List.replicate j d).foldl max d = d := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [List.replicate_succ] using ih
  have hshort : min d (π - d) = d := min_eq_left (by linarith)
  have hhalf : ¬ π / 2 < 0 := not_lt_of_ge (by positivity)
  have hcount : (0 :: List.replicate (n + 1) d).countP
      (fun s => decide (π / 2 < s)) = 0 := by
    simp [hhalf, hπ]
  unfold foldedBand
  rw [hcount]
  simp [hshort, Real.pi_pos.le, nsmul_eq_mul,
    List.foldl_cons, List.replicate_succ, max_eq_right hd, hmax, add_mul, add_comm]

private theorem reachable_iff_operator (axes : List Space) (x y : Space) :
    Reachable axes x y ↔ ∃ P, Achieves axes P ∧ P x = y := by
  induction axes generalizing x with
  | nil => simp [Reachable, Achieves, eq_comm]
  | cons a axes ih =>
    constructor
    · rintro ⟨U, hU, h⟩
      obtain ⟨P, hP, he⟩ := (ih (U x)).mp h
      exact ⟨P * U, ⟨U, hU, P, hP, rfl⟩, he⟩
    · rintro ⟨_, ⟨U, hU, P, hP, rfl⟩, he⟩
      exact ⟨U, hU, (ih (U x)).mpr ⟨P, hP, he⟩⟩

private theorem determinant_mul (P R : Orthogonal) :
    determinant (P * R) = determinant P * determinant R := by
  change LinearMap.det (P.toLinearMap * R.toLinearMap) = _
  exact map_mul _ _ _

private theorem achieves_det {axes : List Space} {P : Orthogonal} (h : Achieves axes P) :
    determinant P = 1 := by
  induction axes generalizing P with
  | nil =>
    have he : P = 1 := h
    exact he ▸ (axisCircle 0).one_mem.1
  | cons a axes ih =>
    obtain ⟨U, hU, Q, hQ, rfl⟩ := h
    rw [determinant_mul, hU.1, ih hQ, mul_one]

private theorem achieves_iff_reachable (a : Space) (axes : List Space)
    (R : Orthogonal) (hR : determinant R = 1) :
    Achieves (a :: axes) R ↔ Reachable (a :: axes) a (R a) := by
  rw [reachable_iff_operator]
  constructor
  · intro h
    exact ⟨R, h, rfl⟩
  · rintro ⟨_, ⟨U, hU, P, hP, rfl⟩, he⟩
    have hfix : P a = R a := by
      change P (U a) = R a at he
      rwa [hU.2] at he
    refine ⟨P⁻¹ * R, ⟨?_, ?_⟩, P, hP, mul_inv_cancel_left P R⟩
    · have h := determinant_mul P (P⁻¹ * R)
      rwa [mul_inv_cancel_left, hR, achieves_det hP, one_mul, eq_comm] at h
    · change P⁻¹ (R a) = a
      rw [← hfix]
      exact P.symm_apply_apply a

/-- For a proper operator, the test for the empty schedule is identity. For a
one-slot schedule it is fixation of the chosen axis. With one change the
endpoint colatitude equals the separation, and with two or more changes it
is bounded by the separation times the number of changes. -/
theorem alternating_schedule_iff {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : angle a b ≤ π / 2) (length : ℕ) (R : Orthogonal) (hR : determinant R = 1) :
    let d := angle a b
    (match length with
      | 0 => Achieves [] R
      | n + 1 => Achieves (alternatingAxes a b n) R) ↔
    (match length with
      | 0 => R = 1
      | 1 => R a = a
      | n + 2 =>
        let t := angle ((alternatingAxes a b (n + 1)).getLastD a) (R a)
        if n = 0 then t = d else t ≤ (n + 1 : ℕ) * d) := by
  cases length with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change Achieves [a] R ↔ R a = a
      constructor
      · rintro ⟨U, hU, P, hP, h⟩
        change P = 1 at hP
        rw [hP, one_mul] at h
        exact h ▸ hU.2
      · intro h
        exact ⟨R, ⟨hR, h⟩, 1, rfl, one_mul R⟩
    | succ n =>
      let d := angle a b
      let axes := alternatingAxes a b (n + 1)
      let t := angle (axes.getLastD a) (R a)
      change Achieves axes R ↔ if n = 0 then t = d else t ≤ (n + 1 : ℕ) * d
      have hRa : ‖R a‖ = 1 := by simpa using ha
      have hlinks : links a axes = 0 :: List.replicate (n + 1) d := by
        rw [show axes = alternatingAxes a b (n + 1) from rfl, alternating_links,
          angle_self (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
      have h := prescribed_axis_word axes a ha (alternating_unit ha hb (n + 1))
      have hreach := h.2.1 (R a) hRa
      rw [h.1, hlinks, foldedBand_replicate (angle_nonneg a b) hd] at hreach
      have hoperator : Achieves axes R ↔ Reachable axes a (R a) :=
        achieves_iff_reachable a (alternatingAxes b a n) R hR
      rw [hoperator, hreach]
      change t ∈ Icc (max 0 (2 * d - (n + 1 : ℕ) * d)) (min π ((n + 1 : ℕ) * d)) ↔ _
      rw [mem_Icc, le_min_iff]
      have ht₀ : 0 ≤ t := angle_nonneg ..
      have htπ : t ≤ π := angle_le_pi ..
      have hd₀ : 0 ≤ d := angle_nonneg ..
      by_cases hn : n = 0
      · subst n
        simp only [Nat.zero_add, Nat.cast_one, one_mul, ite_true]
        rw [show 2 * d - d = d by ring, max_eq_right hd₀]
        exact ⟨fun h => le_antisymm h.2.2 h.1, fun h => ⟨h.ge, htπ, h.le⟩⟩
      · rw [ite_eq_right hn, max_eq_left]
        · exact ⟨fun h => h.2.2, fun h => ⟨ht₀, htπ, h⟩⟩
        · have h₂ : (2 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
          exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right h₂ hd₀)

private def axis (a b : Space) (label : Bool) : Space := if label then b else a

private theorem scheduled_word (a b : Space) (s : Bool) (n : ℕ) (R : Orthogonal)
    (h : Achieves (alternatingAxes (axis a b s) (axis a b (!s)) n) R) :
    ∃ w : List (Bool × Orthogonal), IsLabeledAxisWord a b w ∧
      (w.map Prod.snd).prod = R ∧ w.length = n + 1 := by
  induction n generalizing s R with
  | zero =>
    obtain ⟨U, hU, P, hP, rfl⟩ := h
    change P = 1 at hP
    subst P
    refine ⟨[(s, U)], ?_, by simp, rfl⟩
    simpa [IsLabeledAxisWord, axis] using hU
  | succ n ih =>
    obtain ⟨U, hU, P, hP, rfl⟩ := h
    have hP' : Achieves (alternatingAxes (axis a b (!s)) (axis a b (!(!s))) n) P := by
      simpa using hP
    obtain ⟨w, hw, hp, hl⟩ := ih (!s) P hP'
    refine ⟨w ++ [(s, U)], ?_, by simp [hp], by simp [hl]⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hw g hg
    · obtain rfl := List.mem_singleton.mp hg
      exact hU

private theorem prepend_slot {a b : Space} {s t : Bool} {n : ℕ} {R U : Orthogonal}
    (hR : Achieves (alternatingAxes (axis a b t) (axis a b (!t)) n) R)
    (hU : U ∈ axisCircle (axis a b s)) :
    ∃ m ≤ n + 1, Achieves (alternatingAxes (axis a b s) (axis a b (!s)) m) (R * U) := by
  by_cases h : t = s
  · subst t
    have merge (rest : List Space)
        (hR : Achieves (axis a b s :: rest) R) :
        Achieves (axis a b s :: rest) (R * U) := by
      obtain ⟨V, hV, P, hP, rfl⟩ := hR
      exact ⟨V * U, (axisCircle _).mul_mem hV hU, P, hP, (mul_assoc P V U).symm⟩
    refine ⟨n, Nat.le_succ n, ?_⟩
    cases n with
    | zero => exact merge [] hR
    | succ n => exact merge _ hR
  · have ht : t = !s := by cases t <;> cases s <;> simp_all
    subst t
    have hR' : Achieves (alternatingAxes (axis a b (!s)) (axis a b s) n) R := by
      simpa using hR
    exact ⟨n + 1, le_rfl, U, hU, R, hR', rfl⟩

private theorem compress_word {a b : Space} (w : List (Bool × Orthogonal))
    (hw : IsLabeledAxisWord a b w) :
    let R := (w.map Prod.snd).prod
    R = 1 ∨ ∃ s n, n + 1 ≤ w.length ∧
      Achieves (alternatingAxes (axis a b s) (axis a b (!s)) n) R := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w g ih =>
    have hU : g.2 ∈ axisCircle (axis a b g.1) := hw g (by simp)
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton]
    right
    rcases ih (fun f hf => hw f (List.mem_append_left _ hf)) with he | ⟨s, n, hn, hR⟩
    · rw [he, one_mul]
      exact ⟨g.1, 0, Nat.succ_le_succ (Nat.zero_le _), g.2, hU, 1, rfl, one_mul _⟩
    · obtain ⟨m, hm, h⟩ := prepend_slot hR hU
      exact ⟨g.1, m, by omega, h⟩

private theorem scheduled_angle_le {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : angle a b ≤ π / 2) (n : ℕ) (R : Orthogonal) (hR : determinant R = 1)
    (h : Achieves (alternatingAxes a b n) R) :
    angle (if Even n then a else b) (R a) ≤ (n : ℝ) * angle a b := by
  have htest := (alternating_schedule_iff ha hb hd (n + 1) R hR).mp h
  cases n with
  | zero =>
    change R a = a at htest
    simp [htest, angle_self (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  | succ n =>
    change (if n = 0 then _ else _) at htest
    rw [alternating_last] at htest
    by_cases hn : n = 0
    · subst n
      simpa using (le_of_eq (by simpa using htest :
        angle b (R a) = angle a b))
    · simpa [hn] using htest

private theorem line_reflection_det (L : Submodule ℝ Space) (hL : Module.finrank ℝ L = 1) :
    determinant L.reflection = 1 := by
  have hd := L.finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hperp : Module.finrank ℝ Lᗮ = 2 := by omega
  rw [determinant, Submodule.det_reflection, hperp]
  norm_num

private theorem flipping_halfturn (a b : Space) :
    ∃ R : Orthogonal, determinant R = 1 ∧ R a = -a ∧ R b = -b := by
  classical
  let K : Submodule ℝ Space := Submodule.span ℝ {a, b}
  have hk : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_le_ncard ({a, b} : Set Space) (Set.toFinite _)).trans
      (by simpa using Set.ncard_insert_le a ({b} : Set Space))
  have hd := K.finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hK : Kᗮ ≠ ⊥ := by
    intro he
    rw [he, finrank_bot, add_zero, hdim] at hd
    omega
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨(ℝ ∙ u).reflection, line_reflection_det _ (finrank_span_singleton hu₀), ?_, ?_⟩
  all_goals
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    apply Submodule.orthogonal_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (by simp)

private theorem swapping_halfturn {a b : Space} (h : ‖a‖ = ‖b‖) (hab : a ≠ b) :
    ∃ R : Orthogonal, determinant R = 1 ∧ R a = -b ∧ R b = -a := by
  let L : Submodule ℝ Space := ℝ ∙ (a - b)
  have ha : L.reflection a = -b := by
    have h' := Submodule.reflection_sub h
    change Lᗮ.reflection a = b at h'
    rw [Submodule.reflection_orthogonal_apply] at h'
    simpa using congrArg Neg.neg h'
  have hb := congrArg (fun v => L.reflection v) ha
  rw [Submodule.reflection_reflection, map_neg] at hb
  exact ⟨L.reflection, line_reflection_det L (finrank_span_singleton (sub_ne_zero.mpr hab)),
    ha, by simpa using (congrArg Neg.neg hb).symm⟩

private theorem witness_angle {a b : Space} (ha : a ≠ 0) (hb : b ≠ 0)
    (n N : ℕ) (R : Orthogonal)
    (hRa : R a = if Even N then -b else -a) :
    angle (if Even n then a else b) (R a) =
      if (Even n ↔ Even N) then π - angle a b else π := by
  by_cases hn : Even n <;> by_cases hN : Even N <;>
    simp [hn, hN, hRa, angle_neg_right, angle_self_neg_of_nonzero ha,
      angle_self_neg_of_nonzero hb, angle_comm b a]

private theorem witness_blocks_schedule {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : angle a b ≤ π / 2) (N n : ℕ) (hshort : ((N - 1 : ℕ) : ℝ) * angle a b < π)
    (hn : n + 1 ≤ N) (R : Orthogonal) (hR : determinant R = 1)
    (hRa : R a = if Even N then -b else -a)
    (h : Achieves (alternatingAxes a b n) R) : False := by
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have hbound := scheduled_angle_le ha hb hd n R hR h
  rw [witness_angle ha₀ hb₀ n N R hRa] at hbound
  have hmul {m : ℕ} (hm : m ≤ N - 1) : (m : ℝ) * angle a b < π :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (angle_nonneg a b)).trans_lt hshort
  by_cases hpar : Even n ↔ Even N
  · rw [ite_eq_left hpar] at hbound
    have hstep : n + 1 ≤ N - 1 := by
      rw [Nat.even_iff, Nat.even_iff] at hpar
      omega
    have hh := hmul hstep
    push_cast at hh
    linarith
  · rw [ite_eq_right hpar] at hbound
    exact (hmul (m := n) (by omega)).not_ge hbound

/-- The sharp uniform length for words in the two full axis circles, with each
label costing one slot. The lower bound quantifies over all labeled words. -/
theorem uniform_word_length {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd₀ : 0 < angle a b) (hd : angle a b ≤ π / 2) :
    let d := angle a b
    let N := ⌈π / d⌉₊
    (∀ R : Orthogonal, determinant R = 1 → ∃ w : List (Bool × Orthogonal),
      IsLabeledAxisWord a b w ∧ (w.map Prod.snd).prod = R ∧ w.length ≤ N + 1) ∧
    ∃ R : Orthogonal, determinant R = 1 ∧ ∀ w : List (Bool × Orthogonal),
      IsLabeledAxisWord a b w → (w.map Prod.snd).prod = R → N < w.length := by
  let N := ⌈π / angle a b⌉₊
  change (∀ R : Orthogonal, _) ∧ ∃ R : Orthogonal, _
  have hN : 2 ≤ N := by
    rw [← Nat.ceil_natCast (R := ℝ) 2]
    apply Nat.ceil_mono
    apply (le_div_iff₀ hd₀).mpr
    norm_num
    linarith
  have hceil := (Nat.ceil_eq_iff (R := ℝ) (a := π / angle a b)
    (show N ≠ 0 by omega)).mp (show ⌈π / angle a b⌉₊ = N from rfl)
  have hshort := (lt_div_iff₀ hd₀).mp hceil.1
  have hcover := (div_le_iff₀ hd₀).mp hceil.2
  constructor
  · intro R hR
    obtain ⟨n, hNsucc⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hn : n ≠ 0 := by omega
    have htest := (alternating_schedule_iff ha hb hd (n + 2) R hR).mpr
    have hR' : Achieves (alternatingAxes a b (n + 1)) R := htest (by
      change (if n = 0 then _ else _)
      rw [ite_eq_right hn, ← hNsucc]
      exact (angle_le_pi ..).trans hcover)
    obtain ⟨w, hw, hp, hl⟩ := scheduled_word a b false (n + 1) R hR'
    exact ⟨w, hw, hp, by omega⟩
  · have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    have hab : a ≠ b := by
      rintro rfl
      rw [angle_self ha₀] at hd₀
      exact lt_irrefl _ hd₀
    obtain ⟨R, hR, hRa, hRb⟩ : ∃ R : Orthogonal, determinant R = 1 ∧
        R a = (if Even N then -b else -a) ∧ R b = (if Even N then -a else -b) := by
      by_cases he : Even N
      · simpa [he] using swapping_halfturn (ha.trans hb.symm) hab
      · simpa [he] using flipping_halfturn a b
    have hne : R ≠ 1 := by
      intro he
      subst R
      have hang := witness_angle ha₀ (norm_ne_zero_iff.mp (by rw [hb]; norm_num)) 0 N 1 hRa
      by_cases heN : Even N <;>
        simp [heN, angle_self ha₀] at hang <;> linarith [pi_pos]
    refine ⟨R, hR, fun w hw hp => ?_⟩
    by_contra! hlen
    rcases compress_word w hw with he | ⟨s, n, hn, h⟩
    · exact hne (hp ▸ he)
    · rw [hp] at h
      cases s
      · exact witness_blocks_schedule ha hb hd N n hshort (hn.trans hlen) R hR hRa h
      · rw [angle_comm a b] at hd hshort
        exact witness_blocks_schedule hb ha hd N n hshort (hn.trans hlen) R hR hRb h

end D5.S3.Geometry.Rotations.TwoAxisUniformRotation
