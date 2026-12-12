/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Realization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Realization. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Classical
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Set

namespace Pineda42339

namespace ModePoint

theorem depth_bounds {last : ℝ} {xs : List Attachment}
    (hg : NonnegativeGaps last xs) (hf : FitsAlong (totalLength last xs) 0 xs)
    (p : ModePoint last xs) :
    0 ≤ p.depth ∧ p.depth ≤ p.position ∧ p.depth ≤ totalLength last xs - p.position := by
  cases he : p.pendantData with
  | none =>
    have hL := p.cut.coordinate_nonneg hg
    have hR := totalLength_nonneg _ _ (p.cut.split_gaps hg).2
    change 0 ≤ p.cut.right.length at hR
    rw [p.cut.right_length] at hR
    simpa only [depth, he, position, Option.elim] using
      (show 0 ≤ (0 : ℝ) ∧ 0 ≤ p.cut.coordinate ∧ 0 ≤ totalLength last xs - p.cut.coordinate
        from ⟨le_rfl, hL, hR⟩)
  | some data =>
    rcases data with ⟨l, s⟩
    obtain ⟨_, hL, hR, hs⟩ := hf.pendant_bounds p he
    simp only [zero_add] at hL hR
    simpa only [depth, he, Option.elim] using
      (show 0 ≤ s ∧ s ≤ p.position ∧ s ≤ totalLength last xs - p.position
        from ⟨hs.1, hs.2.trans hL, hs.2.trans hR⟩)

theorem pathDistance_le_spine {last : ℝ} {xs : List Attachment}
    (hg : NonnegativeGaps last xs) (hf : FitsAlong (totalLength last xs) 0 xs)
    (p q : ModePoint last xs) : p.pathDistance q ≤ totalLength last xs := by
  obtain ⟨hp, hpL, hpR⟩ := p.depth_bounds hg hf
  obtain ⟨hq, hqL, hqR⟩ := q.depth_bounds hg hf
  unfold pathDistance
  split
  · apply abs_le.mpr
    constructor <;> linarith
  · rcases le_total p.position q.position with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith

theorem endpoints_pathDistance {last : ℝ} {xs : List Attachment}
    (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1) :
    ModePoint.pathDistance (.spine (SpinalMode.firstCut hlast.le fun e he => (hg e he).le))
      (.spine (SpinalMode.lastCut hlast.le xs)) = totalLength last xs := by
  let p := SpinalMode.firstCut hlast.le (fun e he => (hg e he).le)
  let q := SpinalMode.lastCut hlast.le xs
  have hp : p.coordinate = 0 := by
    unfold p SpinalMode.firstCut
    rcases xs with _ | ⟨⟨_, _⟩, _⟩ <;> rfl
  have hq : q.coordinate = totalLength last xs := by
    change q.left.length = _
    rw [show q.left = (last, xs) from SpinalMode.lastCut_left hlast.le]
    rfl
  have hD := totalLength_pos last xs hlast hg
  change (if p.coordinate = q.coordinate ∧ (none : Option (ℕ × ℕ)) = none
    then |(0 : ℝ) - 0| else 0 + |q.coordinate - p.coordinate| + 0) = _
  rw [hp, hq]
  simp [hD.ne, abs_of_pos hD]

end ModePoint

theorem realization_diameter {X : Type*} [PseudoMetricSpace X] {last : ℝ}
    {xs : List Attachment} (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hf : FitsAlong (totalLength last xs) 0 xs) (toPoint : ModePoint last xs → X)
    (hsurj : Function.Surjective toPoint)
    (hdist : ∀ p q, dist (toPoint p) (toPoint q) = p.pathDistance q) :
    Metric.diam (univ : Set X) = totalLength last xs := by
  let a := toPoint (.spine (SpinalMode.firstCut hlast.le fun e he => (hg e he).le))
  let b := toPoint (.spine (SpinalMode.lastCut hlast.le xs))
  have hD := totalLength_pos last xs hlast hg
  have hu (x y : X) : dist x y ≤ totalLength last xs := by
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hdist]
    exact ModePoint.pathDistance_le_spine ⟨hlast.le, fun e he => (hg e he).le⟩ hf p q
  have hb : Bornology.IsBounded (univ : Set X) :=
    (Metric.isBounded_iff_subset_closedBall a).2
      ⟨_, fun x _ => Metric.mem_closedBall.2 (hu x a)⟩
  have hab : dist a b = totalLength last xs :=
    (hdist _ _).trans (ModePoint.endpoints_pathDistance hlast hg)
  exact le_antisymm (Metric.diam_le_of_forall_dist_le hD.le (fun x _ y _ => hu x y))
    (hab ▸ Metric.dist_le_diam_of_mem hb (mem_univ a) (mem_univ b))

namespace Pendants

theorem allZero_atIndex {k : ℝ} {ls : List ℝ} (ps : Pendants k ls) (hz : ps.allZero)
    (i : Fin ls.length) (s : ℝ) (hs : s ∈ Icc 0 ls[i]) : (ps.atIndex i).value s = 0 := by
  induction ps generalizing s with
  | nil => exact Fin.elim0 i
  | cons e ps ih =>
    refine Fin.cases ?_ (fun j => ?_) i s hs
    · exact hz.1
    · intro t ht
      change (ps.atIndex j).value t = 0
      exact ih hz.2 j t ht

end Pendants

namespace SpinalMode

theorem allZero_iff_valueAt {k last : ℝ} {xs : List Attachment}
    (m : SpinalMode k last xs) (hg : ∀ e ∈ xs, 0 ≤ e.1) :
    m.allZero ↔ ∀ p : ModePoint last xs, m.valueAt p = 0 := by
  induction m with
  | finish e =>
    constructor
    · intro hz p
      cases p with
      | spine p =>
        cases p with
        | final t ht => exact hz t ht
    · intro hz t ht
      exact hz (.spine (.final t ht))
  | @cons g ls rest e ps m ih =>
    have hg' : ∀ e ∈ rest, 0 ≤ e.1 := fun e he => hg e (by simp [he])
    constructor
    · intro hz p
      cases p with
      | spine p =>
        cases p with
        | here t ht => exact hz.1 t ht
        | next p =>
          rw [valueAt_spine]
          change (m.cutState p).1 = 0
          exact (m.valueAt_spine p) ▸ (ih hg').1 hz.2.2 (.spine p)
      | pendant hg i s hs => exact ps.allZero_atIndex hz.2.1 i s hs
      | later p => exact (ih hg').1 hz.2.2 p
    · intro hz
      exact ⟨fun t ht => hz (.spine (.here t ht)),
        ps.allZero_of_forall (fun i s hs => by
          have hv := hz (ModePoint.pendant (g := g) (ls := ls) (rest := rest)
            (hg (g, ls) (by simp)) i s hs)
          change (ps.atIndex i).value s = 0 at hv
          exact hv),
        (ih hg').2 (fun p => hz (.later p))⟩

end SpinalMode

/-- Interface for a finite geometric graph with its real classical operator.
The representative map must preserve all distances and all values of the mode.
Every classical layout eigenvalue must be an eigenvalue of the original operator. -/
theorem first_classical_eigenfunction_on_realization {X : Type*} [PseudoMetricSpace X]
    {last ev : ℝ} {xs : List Attachment}
    (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hf : FitsAlong (totalLength last xs) 0 xs) (hoc : ∀ e ∈ xs, e.2 ≠ [])
    (toPoint : ModePoint last xs → X) (hsurj : Function.Surjective toPoint)
    (hdist : ∀ p q, dist (toPoint p) (toPoint q) = p.pathDistance q)
    (positiveSpectrum : Set ℝ)
    (hSpectrum : SpinalMode.ClassicalEigenvalues last xs ⊆ positiveSpectrum)
    (hev : 0 < ev) (hfirst : IsLeast positiveSpectrum ev)
    (u : X → ℝ) (m : SpinalMode (Real.sqrt ev) last xs)
    (hval : ∀ p, u (toPoint p) = m.valueAt p)
    (hN : m.leftSlope = 0) (hK : m.ClassicalKirchhoff) (hne : ∃ x, u x ≠ 0)
    (p q : X) (hp : ∀ r, u r ≤ u p) (hq : ∀ r, u q ≤ u r) :
    dist p q = Metric.diam (univ : Set X) := by
  have hk := Real.sqrt_pos.2 hev
  have hn : ¬m.allZero := by
    intro hz
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, rfl⟩ := hsurj x
    exact hx ((hval p).trans ((m.allZero_iff_valueAt fun e he => (hg e he).le).1 hz p))
  have hmem : Real.sqrt ev ^ 2 ∈ SpinalMode.ClassicalEigenvalues last xs :=
    ⟨_, hk, rfl, m, hN, hK, hn⟩
  have hmin : IsLeast (SpinalMode.ClassicalEigenvalues last xs) (Real.sqrt ev ^ 2) := by
    refine ⟨hmem, fun μ hμ => ?_⟩
    rw [Real.sq_sqrt hev.le]
    exact hfirst.2 (hSpectrum hμ)
  obtain ⟨a, rfl⟩ := hsurj p
  obtain ⟨b, rfl⟩ := hsurj q
  rw [hdist, realization_diameter hlast hg hf toPoint hsurj hdist]
  exact SpinalMode.first_classical_eigenmode_all_extrema hlast hg hf hoc (Real.sqrt_pos.2 hev)
    hmin m hN hK hn a b (fun r => by simpa only [hval] using hp (toPoint r))
    (fun r => by simpa only [hval] using hq (toPoint r))

end Pineda42339
