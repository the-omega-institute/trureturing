/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/MidpointPoints
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: MidpointPoints. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Midpoint

noncomputable section

open Set

namespace Pineda42339.Midpoint

private theorem flip_mem {h s : ℝ} (hs : s ∈ Icc 0 h) : h - s ∈ Icc 0 h :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

def point {h : ℝ} {ls : List ℝ} (hh : 0 < h) (i : Leg ls) :
    (s : ℝ) → s ∈ Icc 0 (length h ls i) → ModePoint h [(h, ls)] :=
  Fin.cases (fun s hs => .spine (.here (h - s) (flip_mem hs)))
    (Fin.cases (fun s hs => .spine (.next (.final s hs)))
      (fun j s hs => .pendant hh.le j s hs)) i

theorem value_point {k h : ℝ} {ls : List ℝ} (hh : 0 < h)
    (e f : CauchyEdge k h) (ps : Pendants k ls) (i : Leg ls) (s : ℝ)
    (hs : s ∈ Icc 0 (length h ls i)) :
    (SpinalMode.cons e ps (.finish f)).valueAt (point hh i s hs) = (edges e f ps i).value s := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i s hs <;> intros <;> rfl

/-- A representative on the spine or a pendant, expressed in center-outward
star coordinates. The fields also account for repeated endpoint representatives. -/
private theorem represent {k h : ℝ} {ls : List ℝ} (hh : 0 < h)
    (m : SpinalMode k h [(h, ls)]) (p : ModePoint h [(h, ls)]) :
    ∃ (i : Leg ls) (s : ℝ) (hs : s ∈ Icc 0 (length h ls i)),
      let q := point hh i s hs
      m.valueAt p = m.valueAt q ∧ p.position = q.position ∧
        p.depth = q.depth ∧ p.pendantIndex = q.pendantIndex := by
  cases m with
  | cons e ps m =>
    cases m with
    | finish f =>
      cases p with
      | spine p =>
        cases p with
        | here t ht =>
          refine ⟨leftLeg, h - t, flip_mem ht, ?_⟩
          have he : h - (h - t) = t := by ring
          change e.value t = e.value (h - (h - t)) ∧ t = h - (h - t) ∧ 0 = 0 ∧ none = none
          simp [he]
        | next p =>
          cases p with
          | final t ht => exact ⟨rightLeg, t, ht, rfl, rfl, rfl, rfl⟩
      | pendant hg i s hs => exact ⟨pendantLeg i, s, hs, rfl, rfl, rfl, rfl⟩
      | later p =>
        cases p with
        | spine p =>
          cases p with
          | final t ht => exact ⟨rightLeg, t, ht, rfl, rfl, rfl, rfl⟩

private theorem allZero_of_star_data_zero {k h : ℝ} {ls : List ℝ}
    (e f : CauchyEdge k h) (ps : Pendants k ls)
    (hval : ∀ (i : Leg ls) s, s ∈ Icc 0 (length h ls i) → (edges e f ps i).value s = 0) :
    (SpinalMode.cons e ps (.finish f)).allZero := by
  refine ⟨fun s hs => ?_, ps.allZero_of_forall fun i s hs => hval (pendantLeg i) s hs,
    fun s hs => hval rightLeg s hs⟩
  have hz := hval leftLeg (h - s) (flip_mem hs)
  change e.value (h - (h - s)) = 0 at hz
  rwa [show h - (h - s) = s by ring] at hz

private theorem point_tip_distance {h : ℝ} {ls : List ℝ} (hh : 0 < h)
    (i j : Leg ls) (hs : h ∈ Icc 0 (length h ls i)) (ht : h ∈ Icc 0 (length h ls j))
    (hij : i ≠ j) :
    ModePoint.pathDistance (point hh i h hs) (point hh j h ht) = h + h := by
  revert hs ht hij
  refine Fin.cases ?_ (Fin.cases ?_ (fun a => ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun b => ?_)) j <;> intro hs ht hij
  · exact (hij rfl).elim
  · change (if h - h = h + h ∧ (none : Option (ℕ × ℕ)) = none
      then |(0 : ℝ) - 0| else 0 + |(h + h) - (h - h)| + 0) = h + h
    have hne : h - h ≠ h + h := by linarith
    rw [ite_eq_right (fun he => hne he.1)]
    simp [abs_of_pos (add_pos hh hh)]
  · change (if h - h = h ∧ (none : Option (ℕ × ℕ)) = some (0, b.val)
      then |(0 : ℝ) - h| else 0 + |h - (h - h)| + h) = h + h
    simp [abs_of_pos hh]
  · change (if h + h = h - h ∧ (none : Option (ℕ × ℕ)) = none
      then |(0 : ℝ) - 0| else 0 + |(h - h) - (h + h)| + 0) = h + h
    have hne : h + h ≠ h - h := by linarith
    rw [ite_eq_right (fun he => hne he.1)]
    rw [show (h - h) - (h + h) = -(h + h) by ring, abs_neg]
    simp [abs_of_pos (add_pos hh hh)]
  · exact (hij rfl).elim
  · change (if h + h = h ∧ (none : Option (ℕ × ℕ)) = some (0, b.val)
      then |(0 : ℝ) - h| else 0 + |h - (h + h)| + h) = h + h
    rw [show h - (h + h) = -h by ring]
    simp [abs_of_pos hh]
  · change (if h = h - h ∧ (some (0, a.val) : Option (ℕ × ℕ)) = none
      then |h - (0 : ℝ)| else h + |(h - h) - h| + 0) = h + h
    simp [abs_of_pos hh]
  · change (if h = h + h ∧ (some (0, a.val) : Option (ℕ × ℕ)) = none
      then |h - (0 : ℝ)| else h + |(h + h) - h| + 0) = h + h
    rw [show h + h - h = h by ring]
    simp [abs_of_pos hh]
  · have hne : a.val ≠ b.val := fun he => hij (congrArg pendantLeg (Fin.ext he))
    change (if h = h ∧ (some (0, a.val) : Option (ℕ × ℕ)) = some (0, b.val)
      then |h - h| else h + |h - h| + h) = h + h
    simp [hne]

/-- The first positive midpoint frequency and all its extremizers, on the
original spine and pendant representatives. -/
theorem all_extrema {k h : ℝ} {ls : List ℝ} (hh : 0 < h)
    (hl : ∀ l ∈ ls, l ∈ Ioc 0 h) (hmin : IsLeast (SpinalMode.Frequencies h [(h, ls)]) k)
    (m : SpinalMode k h [(h, ls)]) (hN : m.initial.2 = 0) (hm : m.satisfies) (hn : ¬m.allZero)
    (p q : ModePoint h [(h, ls)]) (hp : ∀ r, m.valueAt r ≤ m.valueAt p)
    (hq : ∀ r, m.valueAt q ≤ m.valueAt r) : ModePoint.pathDistance p q = h + h := by
  have hk : k = Real.pi / (h + h) := le_antisymm (hmin.2 (least_frequency hh hl).1)
    ((least_frequency hh hl).2 hmin.1)
  subst k
  obtain ⟨i, s, hs, hvp, hxp, hdp, hip⟩ := represent hh m p
  obtain ⟨j, t, ht, hvq, hxq, hdq, hiq⟩ := represent hh m q
  cases m with
  | cons e ps m =>
    cases m with
    | finish f =>
      obtain ⟨hstar, hv⟩ := star_coordinates e f ps hh (fun l hm => (hl l hm).1) hN hm
      have hne : e.value h ≠ 0 ∨ ∃ i, amplitude e f ps i ≠ 0 := by
        by_contra! h
        exact hn (allZero_of_star_data_zero e f ps fun i s hs => by
          rw [hv i s hs, h.1, h.2 i]
          simp [legValue])
      have hpoint (i : Leg ls) (s : ℝ) (hs : s ∈ Icc 0 (length h ls i)) :=
        (value_point hh e f ps i s hs).trans (hv i s hs)
      obtain ⟨hs', ht', hij, _⟩ := midpoint_star_all_extrema hh (length h ls) (length_fit hh hl)
        ⟨leftLeg, rfl⟩ hstar hne hs ht
        (fun a u hu => by simpa only [hvp, hpoint] using hp (point hh a u hu))
        (fun a u hu => by simpa only [hvq, hpoint] using hq (point hh a u hu))
      subst s
      subst t
      have he : ModePoint.pathDistance p q = ModePoint.pathDistance (point hh i h hs) (point hh j h ht) := by
        unfold ModePoint.pathDistance
        rw [hxp, hxq, hdp, hdq, hip, hiq]
      exact he.trans (point_tip_distance hh i j hs ht hij)

end Pineda42339.Midpoint
