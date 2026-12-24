/- GID: D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite candidates for a common axial correction across equatorial pulse pairs. -/

module

public import D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.LinearCombination

/-! # Common axial correction of finitely many reversed pulse words -/

namespace D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax

open Quaternion TwoPulseOrder VirtualZCorrection
open scoped Topology

noncomputable section

@[expose] public section

/-- The coordinate dot product in the scalar–axial plane. -/
def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- The squared radius in the scalar–axial plane. -/
def radiusSq (c : ℝ × ℝ) : ℝ := c.1 ^ 2 + c.2 ^ 2

/-- A positive quarter-turn in the scalar–axial plane. -/
def quarterTurn (c : ℝ × ℝ) : ℝ × ℝ := (-c.2, c.1)

/-- Representatives of candidate lines, with zero vectors excluded. -/
def candidates {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) : Finset (ℝ × ℝ) := by
  classical
  let pairs : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  exact insert (1, 0) (((Finset.univ.image v ∪
    pairs.image (fun p => quarterTurn (v p.1 - v p.2))) ∪
    pairs.image (fun p => quarterTurn (v p.1 + v p.2))).erase 0)

/-- The minimum squared overlap with a common direction. The square makes the
score invariant under negation of the direction or any row. A zero row forces
the score to be zero for every direction. -/
def score {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ × ℝ) (u : ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => dot (v i) u ^ 2)

/-- The unit-direction score evaluated on a nonzero representative without square roots. -/
def normalizedScore {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ × ℝ) (c : ℝ × ℝ) :
    ℝ := score v c / radiusSq c

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem mem_candidates {v : ι → ℝ × ℝ} {c : ℝ × ℝ} :
    c ∈ candidates v ↔ c ≠ 0 ∧
      (c = (1, 0) ∨ (∃ i, c = v i) ∨
        (∃ i j, i ≠ j ∧ (c = quarterTurn (v i - v j) ∨ c = quarterTurn (v i + v j)))) := by
  classical
  simp only [candidates, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
  have he : ((1, 0) : ℝ × ℝ) ≠ 0 := by
    intro h
    have := congrArg Prod.fst h
    norm_num at this
  grind

private theorem radiusSq_nonneg (c : ℝ × ℝ) : 0 ≤ radiusSq c :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem radiusSq_pos {c : ℝ × ℝ} (hc : c ≠ 0) : 0 < radiusSq c := by
  by_contra! h
  apply hc
  unfold radiusSq at h
  have h₁ : c.1 = 0 := by nlinarith [sq_nonneg c.2]
  have h₂ : c.2 = 0 := by nlinarith [sq_nonneg c.1]
  exact Prod.ext h₁ h₂

private def normalize (c : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 / Real.sqrt (radiusSq c), c.2 / Real.sqrt (radiusSq c))

private theorem normalize_unit {c : ℝ × ℝ} (hc : c ≠ 0) : radiusSq (normalize c) = 1 := by
  simp only [radiusSq, normalize, div_pow, ← add_div]
  change radiusSq c / Real.sqrt (radiusSq c) ^ 2 = 1
  rw [Real.sq_sqrt (radiusSq_nonneg c), div_self (radiusSq_pos hc).ne']

private theorem score_normalize (v : ι → ℝ × ℝ) {c : ℝ × ℝ} (hc : c ≠ 0) :
    score v (normalize c) = normalizedScore v c := by
  have h (i : ι) : dot (v i) (normalize c) ^ 2 = dot (v i) c ^ 2 / radiusSq c := by
    simp only [dot, normalize, ← mul_div_assoc, ← add_div, div_pow,
      Real.sq_sqrt (radiusSq_nonneg c)]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dot (v i) c ^ 2)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => dot (v j) (normalize c) ^ 2)
  change score v c = _ at hi
  change score v (normalize c) = _ at hj
  refine le_antisymm ?_ ?_
  · unfold normalizedScore
    rw [hi, ← h i]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  · rw [hj, h]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (radiusSq_pos hc).le

private theorem normalizedScore_nonneg (v : ι → ℝ × ℝ) (c : ℝ × ℝ) :
    0 ≤ normalizedScore v c :=
  div_nonneg (Finset.le_inf' _ _ (fun i _ => sq_nonneg (dot (v i) c))) (radiusSq_nonneg c)

private def det (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private theorem normalizedScore_eq_of_parallel (v : ι → ℝ × ℝ) {c u : ℝ × ℝ}
    (hc : c ≠ 0) (hu : radiusSq u = 1) (hp : det c u = 0) :
    normalizedScore v c = score v u := by
  unfold det at hp
  have h (a : ℝ × ℝ) : dot a c ^ 2 = radiusSq c * dot a u ^ 2 := by
    have h₁ : dot a c * u.1 = dot a u * c.1 := by
      unfold dot
      linear_combination -a.2 * hp
    have h₂ : dot a c * u.2 = dot a u * c.2 := by
      unfold dot
      linear_combination a.1 * hp
    unfold radiusSq at hu ⊢
    linear_combination (dot a c * u.1 + dot a u * c.1) * h₁ +
      (dot a c * u.2 + dot a u * c.2) * h₂ - dot a c ^ 2 * hu
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dot (v i) c ^ 2)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => dot (v j) u ^ 2)
  change score v c = _ at hi
  change score v u = _ at hj
  unfold normalizedScore
  have hr := radiusSq_pos hc
  refine le_antisymm ((div_le_iff₀ hr).2 ?_) ((le_div_iff₀ hr).2 ?_)
  · rw [mul_comm, hj, ← h]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · rw [hi, h, mul_comm]
    gcongr
    exact Finset.inf'_le _ (Finset.mem_univ i)

private theorem compact_unitCircle : IsCompact {u : ℝ × ℝ | radiusSq u = 1} := by
  have hclosed : IsClosed {u : ℝ × ℝ | radiusSq u = 1} :=
    isClosed_eq (by unfold radiusSq; fun_prop) continuous_const
  have hbox : {u : ℝ × ℝ | radiusSq u = 1} ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    change u.1 ^ 2 + u.2 ^ 2 = 1 at hu
    exact ⟨⟨by nlinarith [sq_nonneg u.2, sq_nonneg (u.1 + 1)],
        by nlinarith [sq_nonneg u.2, sq_nonneg (u.1 - 1)]⟩,
      ⟨by nlinarith [sq_nonneg u.1, sq_nonneg (u.2 + 1)],
        by nlinarith [sq_nonneg u.1, sq_nonneg (u.2 - 1)]⟩⟩
  rw [← Set.inter_eq_right.mpr hbox]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right hclosed

/-- An isolated active line can be improved unless it is parallel to the maximizer. -/
private theorem improve_active (v : ι → ℝ × ℝ) {u p : ℝ × ℝ} (hu : radiusSq u = 1)
    (hm : score v u = dot p u ^ 2) (hmpos : 0 < score v u) (hp : det p u ≠ 0)
    (hactive : ∀ j, dot (v j) u ^ 2 = score v u → v j = p ∨ v j = -p) :
    ∃ w, radiusSq w = 1 ∧ score v u < score v w := by
  let m := dot p u
  have hm' : score v u = m ^ 2 := hm
  let moved (t : ℝ) : ℝ × ℝ := (u.1 + t * m * p.1, u.2 + t * m * p.2)
  have moved_zero : moved 0 = u := by simp [moved]
  have hgap : radiusSq p - m ^ 2 = det p u ^ 2 := by
    unfold m dot det radiusSq at *
    linear_combination -(p.1 ^ 2 + p.2 ^ 2) * hu
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, score v u < dot (v j) u ^ 2 →
      score v u * radiusSq (moved t) < dot (v j) (moved t) ^ 2 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : score v u < dot (v j) u ^ 2
    · have hl : Continuous (fun t => score v u * radiusSq (moved t)) := by
        unfold moved radiusSq
        fun_prop
      have hr : Continuous (fun t => dot (v j) (moved t) ^ 2) := by
        unfold moved dot
        fun_prop
      have h := hl.continuousAt.eventually_lt hr.continuousAt
        (show score v u * radiusSq (moved 0) < dot (v j) (moved 0) ^ 2 by
          simpa only [moved_zero, hu, mul_one] using hj)
      exact h.mono fun _ ht _ => ht
    · simp [hj]
  have htpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, hl⟩ := (htpos.and (hlocal.filter_mono nhdsWithin_le_nhds)).exists
  have hstep : dot p (moved t) ^ 2 - score v u * radiusSq (moved t) =
      (radiusSq p - m ^ 2) * (2 * t * m ^ 2 + t ^ 2 * m ^ 2 * radiusSq p) := by
    rw [hm']
    unfold moved m dot radiusSq at *
    linear_combination -(p.1 * u.1 + p.2 * u.2) ^ 2 * hu
  have hstrict : score v u * radiusSq (moved t) < dot p (moved t) ^ 2 := by
    have hm2 : 0 < m ^ 2 := hm' ▸ hmpos
    have hgapPos : 0 < radiusSq p - m ^ 2 := hgap.symm ▸ sq_pos_of_ne_zero hp
    have hpos := mul_pos hgapPos
      (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) hm2)
        (mul_nonneg (mul_nonneg (sq_nonneg t) hm2.le) (radiusSq_nonneg p)))
    linarith only [hstep, hpos]
  have hn : moved t ≠ 0 := by
    intro hz
    simp [hz, dot, radiusSq] at hstrict
  refine ⟨normalize (moved t), normalize_unit hn, ?_⟩
  rw [score_normalize _ hn, normalizedScore, lt_div_iff₀ (radiusSq_pos hn), score]
  apply (Finset.lt_inf'_iff ..).mpr
  intro j _
  rcases (show score v u ≤ dot (v j) u ^ 2 from Finset.inf'_le _ (Finset.mem_univ j)).lt_or_eq
    with hlt | heq
  · exact hl j hlt
  · rcases hactive j heq.symm with hj | hj
    · rwa [hj]
    · have hneg : dot (-p) (moved t) ^ 2 = dot p (moved t) ^ 2 := by
        simp only [dot, Prod.fst_neg, Prod.snd_neg]
        ring
      rwa [hj, hneg]

private theorem quarterTurn_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : quarterTurn v ≠ 0 := by
  intro h
  apply hv
  have h₁ := congrArg Prod.snd h
  have h₂ := congrArg Prod.fst h
  exact Prod.ext h₁ (neg_eq_zero.mp h₂)

private theorem planar_attainment (v : ι → ℝ × ℝ) :
    ∃ c ∈ candidates v, ∀ u, radiusSq u = 1 → score v u ≤ normalizedScore v c := by
  have hc : Continuous (score v) := by
    unfold score
    apply Continuous.finset_inf'_apply Finset.univ_nonempty
    intro i _
    unfold dot
    fun_prop
  obtain ⟨u, hu, hmax⟩ := compact_unitCircle.exists_isMaxOn
    ⟨(1, 0), by norm_num [radiusSq]⟩ hc.continuousOn
  change radiusSq u = 1 at hu
  by_cases hz : score v u ≤ 0
  · refine ⟨(1, 0), by classical simp [candidates], fun w hw => ?_⟩
    exact (hmax (show w ∈ {u : ℝ × ℝ | radiusSq u = 1} from hw)).trans
      (hz.trans (normalizedScore_nonneg v _))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dot (v i) u ^ 2)
  change score v u = _ at hi
  have finish (c : ℝ × ℝ) (hm : c ∈ candidates v) (hp : det c u = 0) :
      ∀ w, radiusSq w = 1 → score v w ≤ normalizedScore v c := by
    rw [normalizedScore_eq_of_parallel v (mem_candidates.mp hm).1 hu hp]
    exact fun w hw => hmax (show w ∈ {u : ℝ × ℝ | radiusSq u = 1} from hw)
  by_cases hp : det (v i) u = 0
  · have hn : v i ≠ 0 := by
      intro h
      simp [h, dot] at hi
      exact hz hi.le
    have hm : v i ∈ candidates v := mem_candidates.mpr ⟨hn, Or.inr (Or.inl ⟨i, rfl⟩)⟩
    exact ⟨v i, hm, finish _ hm hp⟩
  by_cases hpair : ∃ c ∈ candidates v, det c u = 0
  · obtain ⟨c, hm, hc⟩ := hpair
    exact ⟨c, hm, finish _ hm hc⟩
  have hactive (j : ι) (hj : dot (v j) u ^ 2 = score v u) : v j = v i ∨ v j = -v i := by
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hi) with he | he
    · left
      by_contra hn
      apply hpair
      refine ⟨quarterTurn (v i - v j), mem_candidates.mpr ⟨?_, ?_⟩, ?_⟩
      · exact quarterTurn_ne_zero (sub_ne_zero.mpr (fun h => hn h.symm))
      · exact Or.inr (Or.inr ⟨i, j, hij, Or.inl rfl⟩)
      · simp only [det, quarterTurn, Prod.fst_sub, Prod.snd_sub]
        unfold dot at he
        linear_combination he
    · right
      by_contra hn
      apply hpair
      refine ⟨quarterTurn (v i + v j), mem_candidates.mpr ⟨?_, ?_⟩, ?_⟩
      · apply quarterTurn_ne_zero
        intro h
        exact hn (eq_neg_of_add_eq_zero_right h)
      · exact Or.inr (Or.inr ⟨i, j, hij, Or.inr rfl⟩)
      · simp only [det, quarterTurn, Prod.fst_add, Prod.snd_add]
        unfold dot at he
        linear_combination -he
  obtain ⟨w, hw, hbetter⟩ := improve_active v hu hi (lt_of_not_ge hz) hp hactive
  exact False.elim ((not_lt_of_ge (hmax (show w ∈ {u : ℝ × ℝ | radiusSq u = 1} from hw))) hbetter)

/-- The scalar and axial coordinates of the relative lifts, one row per scenario. -/
def rows (s : Slot) (A B : ι → ℍ[ℝ]) (i : ι) : ℝ × ℝ :=
  ((slotRelative s (A i) (B i)).re, (slotRelative s (A i) (B i)).imK)

/-- The axial lift of the normalized candidate direction. -/
def axialPhase (c : ℝ × ℝ) : ℍ[ℝ] :=
  ⟨c.1 / Real.sqrt (radiusSq c), 0, 0, c.2 / Real.sqrt (radiusSq c)⟩

/-- The maximum over both the scenario and the unit pure input, with an attaining pair. -/
def IsFamilyWorst (A B : ι → ℍ[ℝ]) (s : Slot) (Z : ℍ[ℝ]) (d : ℝ) : Prop :=
  (∀ i x, IsUnitPure x → blochChord (B i * A i) (word s (A i) (B i) Z) x ≤ d) ∧
    ∃ i x, IsUnitPure x ∧ blochChord (B i * A i) (word s (A i) (B i) Z) x = d

/-- The family squared chord as a function of the slot and the common axial lift. -/
def familyLoss (A B : ι → ℍ[ℝ]) (s : Slot) (Z : ℍ[ℝ]) : ℝ :=
  4 * (1 - score (rows s A B) (Z.re, Z.imK))

private theorem family_worst {A B : ι → ℍ[ℝ]} {s : Slot} {Z : ℍ[ℝ]}
    (h : ∀ i, IsWorst (B i * A i) (word s (A i) (B i) Z)
      (4 * (1 - overlap (slotRelative s (A i) (B i)) Z ^ 2))) :
    IsFamilyWorst A B s Z (familyLoss A B s Z) := by
  refine ⟨fun i x hx => (h i).1 x hx |>.trans ?_, ?_⟩
  · have hi : score (rows s A B) (Z.re, Z.imK) ≤
        overlap (slotRelative s (A i) (B i)) Z ^ 2 :=
      Finset.inf'_le _ (Finset.mem_univ i)
    unfold familyLoss
    linarith only [hi]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => dot (rows s A B i) (Z.re, Z.imK) ^ 2)
    obtain ⟨x, hx, he⟩ := (h i).2
    exact ⟨i, x, hx, he.trans (by
      change 4 * (1 - dot (rows s A B i) (Z.re, Z.imK) ^ 2) = _
      unfold familyLoss score
      rw [hi])⟩

private theorem lift_axial {c : ℝ × ℝ} (hc : c ≠ 0) : IsAxial (axialPhase c) := by
  refine ⟨rfl, rfl, ?_⟩
  simpa only [axialPhase, normSq_def', zero_pow (by decide : 2 ≠ 0), add_zero, radiusSq, normalize]
    using normalize_unit hc

private theorem axial_unit {Z : ℍ[ℝ]} (hZ : IsAxial Z) : radiusSq (Z.re, Z.imK) = 1 := by
  simpa [radiusSq, normSq_def', hZ.1, hZ.2.1] using hZ.2.2

private theorem best_slot (A B : ι → ℍ[ℝ]) (hend : rows .input A B = rows .output A B) :
    ∃ s c, (s = .output ∨ s = .middle) ∧ c ∈ candidates (rows s A B) ∧
      ∀ r u, radiusSq u = 1 → score (rows r A B) u ≤ normalizedScore (rows s A B) c := by
  obtain ⟨e, he, hemax⟩ := planar_attainment (rows .output A B)
  obtain ⟨m, hm, hmmax⟩ := planar_attainment (rows .middle A B)
  rcases le_total (normalizedScore (rows .middle A B) m) (normalizedScore (rows .output A B) e)
    with h | h
  · refine ⟨.output, e, Or.inl rfl, he, fun r u hu => ?_⟩
    cases r with
    | output => exact hemax u hu
    | middle => exact (hmmax u hu).trans h
    | input => rw [hend]; exact hemax u hu
  · refine ⟨.middle, m, Or.inr rfl, hm, fun r u hu => ?_⟩
    cases r with
    | output => exact (hemax u hu).trans h
    | middle => exact hmmax u hu
    | input => rw [hend]; exact (hemax u hu).trans h

/-- One slot and one axial lift attain the finite-family minimax. The selected nonzero
direction maximizes the normalized score over the candidate sets. Every axial lift has
an attained worst chord in each scenario and over the family. -/
theorem common_axial_phase_minimax (u v : ι → ℍ[ℝ]) (α β : ι → ℝ)
    (hu : ∀ i, normSq (u i).im = 1) (hv : ∀ i, normSq (v i).im = 1)
    (huK : ∀ i, (u i).imK = 0) (hvK : ∀ i, (v i).imK = 0) :
    let A := fun i => pulse (u i) (α i)
    let B := fun i => pulse (v i) (β i)
    rows .input A B = rows .output A B ∧
      ∃ s c, (s = .output ∨ s = .middle) ∧ c ∈ candidates (rows s A B) ∧
        (∀ r d, d ∈ candidates (rows r A B) →
          normalizedScore (rows r A B) d ≤ normalizedScore (rows s A B) c) ∧
        IsAxial (axialPhase c) ∧
        (∀ r Z, IsAxial Z →
          (∀ i, IsWorst (B i * A i) (word r (A i) (B i) Z)
            (4 * (1 - overlap (slotRelative r (A i) (B i)) Z ^ 2))) ∧
          IsFamilyWorst A B r Z (familyLoss A B r Z) ∧
          4 * (1 - normalizedScore (rows s A B) c) ≤ familyLoss A B r Z) ∧
        IsFamilyWorst A B s (axialPhase c) (4 * (1 - normalizedScore (rows s A B) c)) := by
  dsimp only
  let A i := pulse (u i) (α i)
  let B i := pulse (v i) (β i)
  have projection i := (virtualZ_correction (hu i) (hv i) (huK i) (hvK i) (α i) (β i)).2.1
  have hend : rows .input A B = rows .output A B := by
    funext i
    have hout := projection i .output
    have hin := projection i .input
    exact Prod.ext (hin.1.trans hout.1.symm) (hin.2.1.trans hout.2.1.symm)
  have hw (r : Slot) (Z : ℍ[ℝ]) (hZ : IsAxial Z) (i : ι) :
      IsWorst (B i * A i) (word r (A i) (B i) Z)
        (4 * (1 - overlap (slotRelative r (A i) (B i)) Z ^ 2)) :=
    ((projection i r).2.2.2.2 Z hZ).1
  obtain ⟨s, c, hs, hc, hmax⟩ := best_slot A B hend
  have hc0 := (mem_candidates.mp hc).1
  have hax := lift_axial hc0
  refine ⟨hend, s, c, hs, hc, ?_, hax, ?_, ?_⟩
  · intro r d hd
    have hd0 := (mem_candidates.mp hd).1
    rw [← score_normalize _ hd0]
    exact hmax r _ (normalize_unit hd0)
  · intro r Z hZ
    refine ⟨hw r Z hZ, family_worst (hw r Z hZ), ?_⟩
    have h := hmax r (Z.re, Z.imK) (axial_unit hZ)
    unfold familyLoss
    linarith only [h]
  · have h := family_worst (hw s (axialPhase c) hax)
    change IsFamilyWorst A B s (axialPhase c) (4 * (1 - score (rows s A B) (normalize c))) at h
    rwa [score_normalize _ hc0] at h

/-- Each of the two equatorial half-turn pairs admits exact correction in any slot.
A common correction has squared worst chord at least (36/25), attained by
the pure axial lift in the output slot. -/
theorem half_turn_pair_gap :
    let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let v : Bool → ℍ[ℝ] := fun i =>
      ⟨0, 2 * (1 / Real.sqrt 5), if i then 1 / Real.sqrt 5 else -(1 / Real.sqrt 5), 0⟩
    let A : Bool → ℍ[ℝ] := fun _ => pulse u Real.pi
    let B : Bool → ℍ[ℝ] := fun i => pulse (v i) Real.pi
    let K : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    (∀ i s, ∃ Z, IsAxial Z ∧ IsWorst (B i * A i) (word s (A i) (B i) Z) 0) ∧
      (∀ s Z, IsAxial Z → 36 / 25 ≤ familyLoss A B s Z) ∧
      IsAxial K ∧ IsFamilyWorst A B .output K (36 / 25) := by
  let a : ℝ := 1 / Real.sqrt 5
  let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let v : Bool → ℍ[ℝ] := fun i => ⟨0, 2 * a, if i then a else -a, 0⟩
  let A : Bool → ℍ[ℝ] := fun _ => pulse u Real.pi
  let B : Bool → ℍ[ℝ] := fun i => pulse (v i) Real.pi
  let K : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have ha : a ^ 2 = 1 / 5 := by
    change (1 / Real.sqrt 5) ^ 2 = 1 / 5
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hu : normSq u.im = 1 := by norm_num [u, normSq_def']
  have hv (i : Bool) : normSq (v i).im = 1 := by
    cases i <;> simp [v, normSq_def'] <;> nlinarith only [ha]
  have hA (i : Bool) : A i = u := by simp [A, pulse]; rfl
  have hB (i : Bool) : B i = v i := by simp [B, pulse]; rfl
  have projection (i : Bool) :=
    (virtualZ_correction hu (hv i) (show u.imK = 0 from rfl)
      (show (v i).imK = 0 from rfl) Real.pi Real.pi).2.1
  have hcoords (s : Slot) (i : Bool) :
      rows s A B i = (3 / 5, if (match s with | .middle => !i | _ => i) then 4 / 5 else -4 / 5) := by
    have hre := (projection i s).1
    have hk := (projection i s).2.1
    change (slotRelative s (A i) (B i)).re = 1 - 2 * axialComm (A i) (B i) ^ 2 at hre
    change (slotRelative s (A i) (B i)).imK =
      2 * axialComm (A i) (B i) * slotScalar s (A i) (B i) at hk
    refine Prod.ext ?_ ?_
    · change (slotRelative s (A i) (B i)).re = 3 / 5
      rw [hre, hA i, hB i]
      cases i <;> simp [u, v, axialComm] <;> linarith only [ha]
    · change (slotRelative s (A i) (B i)).imK =
        (if (match s with | .middle => !i | _ => i) then 4 / 5 else -4 / 5)
      rw [hk, hA i, hB i]
      cases s <;> cases i <;> simp [u, v, axialComm, slotScalar, axisDot] <;> nlinarith only [ha]
  have hw (s : Slot) (Z : ℍ[ℝ]) (hZ : IsAxial Z) (i : Bool) :
      IsWorst (B i * A i) (word s (A i) (B i) Z)
        (4 * (1 - dot (rows s A B i) (Z.re, Z.imK) ^ 2)) :=
    ((projection i s).2.2.2.2 Z hZ).1
  have hsingle (i : Bool) (s : Slot) :
      ∃ Z, IsAxial Z ∧ IsWorst (B i * A i) (word s (A i) (B i) Z) 0 := by
    let c := rows s A B i
    let Z : ℍ[ℝ] := ⟨c.1, 0, 0, c.2⟩
    have hc : radiusSq c = 1 := by
      unfold c
      rw [hcoords]
      split <;> norm_num [radiusSq]
    have hZ : IsAxial Z := ⟨rfl, rfl, by
      simpa [Z, normSq_def', radiusSq] using hc⟩
    have he : dot c (Z.re, Z.imK) = 1 := by
      change c.1 * c.1 + c.2 * c.2 = 1
      simpa only [radiusSq, pow_two] using hc
    refine ⟨Z, hZ, ?_⟩
    have h := hw s Z hZ i
    change IsWorst _ _ (4 * (1 - dot c (Z.re, Z.imK) ^ 2)) at h
    simpa [he] using h
  have hlower (s : Slot) (Z : ℍ[ℝ]) (hZ : IsAxial Z) : 36 / 25 ≤ familyLoss A B s Z := by
    have hunit : Z.re ^ 2 + Z.imK ^ 2 = 1 := axial_unit hZ
    have hscore : score (rows s A B) (Z.re, Z.imK) ≤ 16 / 25 := by
      let i : Bool := if Z.re * Z.imK ≤ 0 then
          match s with | .middle => false | _ => true
        else
          match s with | .middle => true | _ => false
      refine (show score (rows s A B) (Z.re, Z.imK) ≤
        dot (rows s A B i) (Z.re, Z.imK) ^ 2 from Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
      rw [hcoords]
      by_cases h : Z.re * Z.imK ≤ 0
      · have hsign : (match s with | .middle => !i | _ => i) = true := by
          cases s <;> simp [i, h]
        rw [hsign]
        norm_num [dot]
        nlinarith only [hunit, h, sq_nonneg Z.re]
      · have hsign : (match s with | .middle => !i | _ => i) = false := by
          cases s <;> simp [i, h]
        rw [hsign]
        norm_num [dot]
        nlinarith only [hunit, le_of_lt (lt_of_not_ge h), sq_nonneg Z.re]
    unfold familyLoss
    linarith only [hscore]
  have hK : IsAxial K := ⟨rfl, rfl, by norm_num [K, normSq_def']⟩
  have hKloss : familyLoss A B .output K = 36 / 25 := by
    have h (i : Bool) : dot (rows .output A B i) (K.re, K.imK) ^ 2 = 16 / 25 := by
      rw [hcoords]
      cases i <;> norm_num [K, dot]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => dot (rows .output A B i) (K.re, K.imK) ^ 2)
    unfold familyLoss score
    rw [hi, h]
    norm_num
  have hbest := family_worst (hw .output K hK)
  rw [hKloss] at hbest
  exact ⟨hsingle, hlower, hK, hbest⟩

end

end

end D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
