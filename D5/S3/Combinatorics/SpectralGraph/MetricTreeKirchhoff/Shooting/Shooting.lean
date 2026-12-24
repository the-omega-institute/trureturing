/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Shooting
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Shooting. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
import Mathlib.Topology.Order.Compact

noncomputable section

open Set Filter

open scoped Topology

namespace Pineda42339

/-- Distance from the preceding attachment, and the lengths of all pendants at this one. -/
abbrev Attachment := ℝ × List ℝ

def coefficient (lengths : List ℝ) (k : ℝ) : ℝ :=
  (lengths.map (fun l => Real.tan (k * l))).sum

def totalLength (last : ℝ) : List Attachment → ℝ
  | [] => last
  | (h, _) :: rest => h + totalLength last rest

/-- Transfer with the Neumann endpoint following a final interval of length `last`. -/
def transfer (last k : ℝ) : List Attachment → State → State
  | [], z => rotate (k * last) z
  | (h, lengths) :: rest, z =>
      transfer last k rest (step (k * h) (coefficient lengths k) z)

def phase (last k : ℝ) : List Attachment → ℝ → ℝ
  | [], θ => θ + k * last
  | (h, lengths) :: rest, θ =>
      phase last k rest (θ + k * h + increment (coefficient lengths k) (θ + k * h))

def terminal (last : ℝ) (attachments : List Attachment) (k : ℝ) : State :=
  transfer last k attachments (1, 0)

def terminalPhase (last : ℝ) (attachments : List Attachment) (k : ℝ) : ℝ :=
  phase last k attachments 0

def neumannRoots (last : ℝ) (attachments : List Attachment) : Set ℝ :=
  {k | 0 < k ∧ k < Real.pi / totalLength last attachments ∧
    (terminal last attachments k).2 = 0}

theorem transfer_has_phase (last k : ℝ) (attachments : List Attachment)
    {r θ : ℝ} (hr : 0 < r) :
    ∃ R > 0, transfer last k attachments (polar r θ) = polar R (phase last k attachments θ) := by
  induction attachments generalizing r θ with
  | nil =>
      exact ⟨r, hr, rotate_polar _ _ _⟩
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      rw [transfer, step, rotate_polar, shear_polar, phase]
      exact ih (mul_pos hr (shearRadius_pos _ _))

theorem terminal_second_eq_zero_iff (last : ℝ) (attachments : List Attachment) (k : ℝ) :
    (terminal last attachments k).2 = 0 ↔
      ∃ n : ℤ, (n : ℝ) * Real.pi = terminalPhase last attachments k := by
  obtain ⟨r, hr, h⟩ := transfer_has_phase last k attachments (r := 1) (θ := 0) zero_lt_one
  have heq : terminal last attachments k = polar r (terminalPhase last attachments k) := by
    simpa [terminal, terminalPhase, polar] using h
  rw [heq]
  simpa [polar, hr.ne'] using (Real.sin_eq_zero_iff (x := terminalPhase last attachments k))

@[simp] lemma coefficient_zero (lengths : List ℝ) : coefficient lengths 0 = 0 := by
  simp [coefficient]

lemma coefficient_nonneg {k : ℝ} {lengths : List ℝ}
    (h : ∀ l ∈ lengths, k * l ∈ Ico 0 (Real.pi / 2)) :
    0 ≤ coefficient lengths k := by
  induction lengths with
  | nil => exact le_rfl
  | cons l rest ih =>
      have hl := h l (by simp)
      exact add_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hl.1 hl.2.le)
        (ih (fun x hx => h x (by simp [hx])))

lemma coefficient_pos {k : ℝ} {l : ℝ} {lengths : List ℝ}
    (h : ∀ b ∈ l :: lengths, k * b ∈ Ioo 0 (Real.pi / 2)) :
    0 < coefficient (l :: lengths) k := by
  have hl := h l (by simp)
  exact add_pos_of_pos_of_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hl.1 hl.2)
    (coefficient_nonneg fun b hb => ⟨(h b (by simp [hb])).1.le, (h b (by simp [hb])).2⟩)

lemma coefficient_continuousOn {s : Set ℝ} (lengths : List ℝ)
    (h : ∀ l ∈ lengths, ∀ k ∈ s, k * l ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContinuousOn (coefficient lengths) s := by
  induction lengths with
  | nil => exact continuousOn_const
  | cons l rest ih =>
      have hm : ContinuousOn (fun k : ℝ => k * l) s := by fun_prop
      have ht := Real.continuousOn_tan_Ioo.comp hm (h l (by simp))
      exact ht.add (ih (fun x hx => h x (by simp [hx])))

lemma coefficient_continuousAt (lengths : List ℝ) {k : ℝ}
    (h : ∀ l ∈ lengths, k * l ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContinuousAt (coefficient lengths) k := by
  induction lengths with
  | nil => exact continuousAt_const
  | cons l rest ih =>
      have hm : ContinuousAt (fun t : ℝ => t * l) k := by fun_prop
      have ht : ContinuousAt Real.tan (k * l) :=
        Real.continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (h l (by simp)))
      have hcomp : ContinuousAt (fun t : ℝ => Real.tan (t * l)) k :=
        ContinuousAt.comp (f := fun t : ℝ => t * l) ht hm
      exact hcomp.add (ih (fun x hx => h x (by simp [hx])))

@[simp] lemma phase_zero (last : ℝ) (attachments : List Attachment) (θ : ℝ) :
    phase last 0 attachments θ = θ := by
  induction attachments generalizing θ with
  | nil => simp [phase]
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      simp [phase, ih]

lemma phase_lower_bound (last k θ : ℝ) (attachments : List Attachment)
    (ha : ∀ entry ∈ attachments, 0 ≤ coefficient entry.2 k) :
    θ + k * totalLength last attachments ≤ phase last k attachments θ := by
  induction attachments generalizing θ with
  | nil => exact le_rfl
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      have hinc : 0 ≤ increment (coefficient lengths k) (θ + k * h) :=
        increment_nonneg (ha (h, lengths) (by simp))
      have hrest := ih (θ + k * h + increment (coefficient lengths k) (θ + k * h))
        (fun entry hm => ha entry (by simp [hm]))
      simpa [phase, totalLength, mul_add, add_assoc] using le_trans (by linarith :
        θ + k * (h + totalLength last rest) ≤
        θ + k * h + increment (coefficient lengths k) (θ + k * h) + k * totalLength last rest) hrest

lemma continuousOn_phase {s : Set ℝ} (last : ℝ) (attachments : List Attachment)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ s)
    (ha : ∀ entry ∈ attachments, ContinuousOn (coefficient entry.2) s) :
    ContinuousOn (fun k => phase last k attachments (θ k)) s := by
  induction attachments generalizing θ with
  | nil =>
      change ContinuousOn (fun k : ℝ => θ k + k * last) s
      fun_prop
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      have hb : ContinuousOn (fun k : ℝ => θ k + k * h) s := by fun_prop
      have hpair := (ha (h, lengths) (by simp)).prodMk hb
      have hc := hb.add (continuous_increment.comp_continuousOn hpair)
      exact ih hc (fun entry hm => ha entry (by simp [hm]))

private lemma angle_in_range {D k l : ℝ} (hD : 0 < D)
    (hk : k ∈ Ico 0 (Real.pi / D)) (hl : l ∈ Ioc 0 (D / 2)) :
    k * l ∈ Ico 0 (Real.pi / 2) := by
  refine ⟨mul_nonneg hk.1 hl.1.le, ?_⟩
  have hfreq : k * D < Real.pi := (lt_div_iff₀ hD).1 hk.2
  have hlen := mul_le_mul_of_nonneg_left hl.2 hk.1
  linarith

/-- The complete list of pendant lengths fits inside the half-diameter. -/
def Fits (D : ℝ) (attachments : List Attachment) : Prop :=
  ∀ entry ∈ attachments, ∀ l ∈ entry.2, l ∈ Ioc 0 (D / 2)

lemma terminalPhase_lower_bound (last : ℝ) (attachments : List Attachment)
    (hD : 0 < totalLength last attachments) (hfit : Fits (totalLength last attachments) attachments)
    {k : ℝ} (hk : k ∈ Ico 0 (Real.pi / totalLength last attachments)) :
    k * totalLength last attachments ≤ terminalPhase last attachments k := by
  simpa [terminalPhase] using phase_lower_bound last k 0 attachments
    (fun entry hm => coefficient_nonneg (fun l hl => angle_in_range hD hk (hfit entry hm l hl)))

lemma terminalPhase_continuousOn (last : ℝ) (attachments : List Attachment)
    (hD : 0 < totalLength last attachments) (hfit : Fits (totalLength last attachments) attachments) :
    ContinuousOn (terminalPhase last attachments) (Ico 0 (Real.pi / totalLength last attachments)) := by
  apply continuousOn_phase last attachments continuousOn_const
  intro entry hm
  apply coefficient_continuousOn
  intro l hl k hk
  have h := angle_in_range hD hk (hfit entry hm l hl)
  exact ⟨by linarith [h.1, Real.pi_pos], h.2⟩

private lemma phase_hits_pi {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b)) (h0 : f 0 = 0) (hπ : Real.pi ≤ f b) :
    ∃ k ∈ Ioc 0 b, f k = Real.pi := by
  have hmem : Real.pi ∈ Icc (f 0) (f b) := ⟨by rw [h0]; exact Real.pi_pos.le, hπ⟩
  obtain ⟨k, hk, heq⟩ := intermediate_value_Icc hb.le hc hmem
  refine ⟨k, ⟨lt_of_le_of_ne hk.1 ?_, hk.2⟩, heq⟩
  rintro rfl
  linarith [Real.pi_pos]

lemma terminalPhase_zero (last : ℝ) (attachments : List Attachment) :
    terminalPhase last attachments 0 = 0 := phase_zero _ _ _

theorem first_root_phase_pi {last : ℝ} {attachments : List Attachment}
    (hD : 0 < totalLength last attachments) (hfit : Fits (totalLength last attachments) attachments)
    {k : ℝ} (hk : IsLeast (neumannRoots last attachments) k) :
    terminalPhase last attachments k = Real.pi := by
  obtain ⟨kpos, kbound, hroot⟩ := hk.1
  have hc := (terminalPhase_continuousOn last attachments hD hfit).mono
    (fun _ hx => ⟨hx.1, hx.2.trans_lt kbound⟩ : Icc 0 k ⊆ Ico 0 _)
  have hφ := terminalPhase_lower_bound last attachments hD hfit ⟨kpos.le, kbound⟩
  have hpos := lt_of_lt_of_le (mul_pos kpos hD) hφ
  have hne := (terminal_second_eq_zero_iff last attachments k).1 hroot
  obtain ⟨n, hn⟩ := hne
  have hnpos : 0 < (n : ℝ) := pos_of_mul_pos_left (hn ▸ hpos) Real.pi_pos.le
  have hnint : 0 < n := by exact_mod_cast hnpos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hπ : Real.pi ≤ terminalPhase last attachments k := by
    rw [← hn]
    simpa using mul_le_mul_of_nonneg_right hn1 Real.pi_pos.le
  obtain ⟨j, hj, hφj⟩ := phase_hits_pi kpos hc (terminalPhase_zero _ _) hπ
  have hjroot : j ∈ neumannRoots last attachments :=
    ⟨hj.1, hj.2.trans_lt kbound, (terminal_second_eq_zero_iff _ _ _).2 ⟨1, by simpa using hφj.symm⟩⟩
  have hkj : k = j := le_antisymm (hk.2 hjroot) hj.2
  simpa [hkj] using hφj

/-- Once the continuous phase reaches π below the threshold, the first positive root exists. -/
theorem exists_first_root_of_phase_ge_pi {last : ℝ} {attachments : List Attachment}
    (hD : 0 < totalLength last attachments) (hfit : Fits (totalLength last attachments) attachments)
    {b : ℝ} (hb : b ∈ Ioo 0 (Real.pi / totalLength last attachments))
    (hπ : Real.pi ≤ terminalPhase last attachments b) :
    ∃ k, IsLeast (neumannRoots last attachments) k ∧ terminalPhase last attachments k = Real.pi := by
  let f := terminalPhase last attachments
  have hc : ContinuousOn f (Icc 0 b) :=
    (terminalPhase_continuousOn last attachments hD hfit).mono (fun _ hx => ⟨hx.1, hx.2.trans_lt hb.2⟩)
  obtain ⟨j, hj, hjπ⟩ := phase_hits_pi hb.1 hc (terminalPhase_zero _ _) hπ
  let S := {k ∈ Icc (0 : ℝ) b | f k = Real.pi}
  have hclosed : IsClosed S := by
    have h : S = Icc 0 b ∩ f ⁻¹' {Real.pi} := rfl
    rw [h]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨k, hk⟩ := (isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)).exists_isLeast
    ⟨j, ⟨hj.1.le, hj.2⟩, hjπ⟩
  have hk0 : 0 < k := by
    refine lt_of_le_of_ne hk.1.1.1 ?_
    rintro rfl
    have h := hk.1.2
    change terminalPhase last attachments 0 = Real.pi at h
    rw [terminalPhase_zero] at h
    exact Real.pi_pos.ne' h.symm
  have hkπ : f k = Real.pi := hk.1.2
  have hkb := hk.1.1.2
  refine ⟨k, ⟨⟨hk0, hkb.trans_lt hb.2, (terminal_second_eq_zero_iff _ _ _).2 ?_⟩, ?_⟩, hkπ⟩
  · exact ⟨1, by simpa using hkπ.symm⟩
  · intro t ht
    by_contra! htk
    obtain ⟨ht0, htK, htroot⟩ := ht
    obtain ⟨n, hn⟩ := (terminal_second_eq_zero_iff _ _ _).1 htroot
    have hφ := terminalPhase_lower_bound last attachments hD hfit ⟨ht0.le, htK⟩
    have htpos := lt_of_lt_of_le (mul_pos ht0 hD) hφ
    have hnpos : 0 < (n : ℝ) := pos_of_mul_pos_left (hn ▸ htpos) Real.pi_pos.le
    have hnint : 0 < n := by exact_mod_cast hnpos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have htπ : Real.pi ≤ f t := by
      change Real.pi ≤ terminalPhase last attachments t
      rw [← hn]
      simpa using mul_le_mul_of_nonneg_right hn1 Real.pi_pos.le
    obtain ⟨v, hv, hvπ⟩ := phase_hits_pi ht0
      (hc.mono (fun _ hx => ⟨hx.1, hx.2.trans (htk.le.trans hkb)⟩))
      (terminalPhase_zero _ _) htπ
    exact (not_lt_of_ge (hk.2 (show v ∈ S from ⟨⟨hv.1.le, hv.2.trans (htk.le.trans hkb)⟩, hvπ⟩)))
      (hv.2.trans_lt htk)

/-- A first occupied attachment strictly before the midpoint forces a root
strictly below the diameter threshold. Later pendants may be half-diameter long. -/
theorem off_center_first_attachment {last h : ℝ} {lengths : List ℝ}
    {rest : List Attachment} (hD : 0 < totalLength last ((h, lengths) :: rest))
    (hfit : Fits (totalLength last ((h, lengths) :: rest)) ((h, lengths) :: rest))
    (hh : h ∈ Ioo 0 (totalLength last ((h, lengths) :: rest) / 2))
    (hne : lengths ≠ []) (hlen : ∀ l ∈ lengths, l ≤ h) :
    ∃ k, IsLeast (neumannRoots last ((h, lengths) :: rest)) k ∧
      terminalPhase last ((h, lengths) :: rest) k = Real.pi := by
  let D := totalLength last ((h, lengths) :: rest)
  let K := Real.pi / D
  have hK : 0 < K := div_pos Real.pi_pos hD
  have hKD : K * D = Real.pi := div_mul_cancel₀ _ hD.ne'
  have hKh : K * h < Real.pi / 2 := by
    have hm := mul_lt_mul_of_pos_left hh.2 hK
    linarith
  have hangle : ∀ l ∈ lengths, K * l ∈ Ioo 0 (Real.pi / 2) := by
    intro l hl
    refine ⟨mul_pos hK (hfit (h, lengths) (by simp) l hl).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hlen l hl) hK.le).trans_lt hKh
  have ha : 0 < coefficient lengths K := by
    cases lengths with
    | nil => exact (hne rfl).elim
    | cons l tail => exact coefficient_pos hangle
  have hcos : Real.cos (K * h) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hK hh.1, Real.pi_pos], hKh⟩).ne'
  let g := fun k : ℝ => k * D + increment (coefficient lengths k) (k * h)
  have hval : Real.pi < g K := by
    change Real.pi < K * D + increment (coefficient lengths K) (K * h)
    rw [hKD]
    exact lt_add_of_pos_right _ (increment_pos ha hcos)
  have hcont : ContinuousAt g K := by
    have ha' := coefficient_continuousAt lengths (fun l hl =>
      ⟨by linarith [(hangle l hl).1, Real.pi_pos], (hangle l hl).2⟩)
    have hmul : ContinuousAt (fun k : ℝ => k * h) K := by fun_prop
    have hpair : ContinuousAt (fun k : ℝ => (coefficient lengths k, k * h)) K :=
      ha'.prodMk hmul
    have hinc : ContinuousAt (fun k : ℝ => increment (coefficient lengths k) (k * h)) K :=
      continuous_increment.continuousAt.comp (f := fun k => (coefficient lengths k, k * h)) hpair
    exact (show ContinuousAt (fun k : ℝ => k * D) K by fun_prop).add hinc
  have hnear : {b | Real.pi < g b} ∈ 𝓝 K :=
    hcont (isOpen_Ioi.mem_nhds hval)
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (max_lt hlu.1 hK)
  have hb : b ∈ Ioo 0 K := ⟨(le_max_right _ _).trans_lt hb₁, hb₂⟩
  have hgb : Real.pi < g b := hsub ⟨(le_max_left _ _).trans_lt hb₁, hb₂.trans hlu.2⟩
  apply exists_first_root_of_phase_ge_pi hD hfit hb
  have hrest := phase_lower_bound last b
    (b * h + increment (coefficient lengths b) (b * h)) rest
    (fun entry hm => coefficient_nonneg (fun l hl =>
      angle_in_range hD ⟨hb.1.le, hb.2⟩ (hfit entry (by simp [hm]) l hl)))
  change Real.pi ≤ phase last b rest (0 + b * h + increment (coefficient lengths b) (0 + b * h))
  simp only [zero_add]
  change Real.pi < b * D + increment (coefficient lengths b) (b * h) at hgb
  have hlenD : D = h + totalLength last rest := rfl
  rw [hlenD, mul_add] at hgb
  linarith

theorem path_no_subthreshold_roots {D : ℝ} (hD : 0 < D) :
    neumannRoots D [] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk0, hkK, hroot⟩ := hk
  change k < Real.pi / D at hkK
  have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk0 hD) ((lt_div_iff₀ hD).1 hkK)
  exact hp.ne' (by simpa [terminal, transfer, rotate] using hroot)

theorem midpoint_no_subthreshold_roots {h : ℝ} {lengths : List ℝ}
    (hh : 0 < h) (hfit : ∀ l ∈ lengths, l ∈ Ioc 0 h) :
    neumannRoots h [(h, lengths)] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk0, hkK, hroot⟩ := hk
  change k < Real.pi / (h + h) at hkK
  have hD : 0 < h + h := add_pos hh hh
  have hθ : k * h ∈ Ico 0 (Real.pi / 2) := by
    refine ⟨(mul_pos hk0 hh).le, ?_⟩
    have := (lt_div_iff₀ hD).1 hkK
    linarith
  have ha : 0 ≤ coefficient lengths k :=
    coefficient_nonneg fun l hl => ⟨mul_nonneg hk0.le (hfit l hl).1.le,
      (mul_le_mul_of_nonneg_left (hfit l hl).2 hk0.le).trans_lt hθ.2⟩
  have hlt := shear_stays_below_half_pi ha hθ
  have hnonneg := increment_nonneg (θ := k * h) ha
  have hphase : terminalPhase h [(h, lengths)] k =
      k * h + increment (coefficient lengths k) (k * h) + k * h := by
    simp [terminalPhase, phase]
  have hs : 0 < Real.sin (terminalPhase h [(h, lengths)] k) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> rw [hphase] <;> linarith [hθ.1, hθ.2, mul_pos hk0 hh]
  obtain ⟨r, hr, heq⟩ :=
    transfer_has_phase h k [(h, lengths)] (r := 1) (θ := 0) zero_lt_one
  have hterm : terminal h [(h, lengths)] k = polar r (terminalPhase h [(h, lengths)] k) := by
    simpa [terminal, terminalPhase, polar] using heq
  rw [hterm] at hroot
  exact (mul_pos hr hs).ne' hroot

end Pineda42339
