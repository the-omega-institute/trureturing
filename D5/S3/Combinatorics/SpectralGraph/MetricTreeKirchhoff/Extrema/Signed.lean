/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Signed
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Signed. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Strict

noncomputable section

open Set

namespace Pineda42339

def CauchyEdge.negate {k l : ℝ} (e : CauchyEdge k l) : CauchyEdge k l where
  value := -e.value
  velocity := -e.velocity
  valueDeriv t ht := by simpa only [Pi.neg_apply, mul_neg] using (e.valueDeriv t ht).neg
  velocityDeriv t ht := by simpa only [Pi.neg_apply, mul_neg] using (e.velocityDeriv t ht).neg

namespace Pendants

def negate {k : ℝ} : {ls : List ℝ} → Pendants k ls → Pendants k ls
  | _, .nil => .nil
  | _, .cons e ps => .cons e.negate ps.negate

theorem negate_satisfies {k U : ℝ} {ls : List ℝ} (ps : Pendants k ls)
    (hm : ps.satisfies U) : ps.negate.satisfies (-U) := by
  induction ps with
  | nil => trivial
  | cons e ps ih =>
    exact ⟨congrArg Neg.neg hm.1, neg_eq_zero.mpr hm.2.1, ih hm.2.2⟩

theorem negate_velocitySum {k : ℝ} {ls : List ℝ} (ps : Pendants k ls) :
    ps.negate.velocitySum = -ps.velocitySum := by
  induction ps with
  | nil => simp [negate, velocitySum]
  | cons e ps ih =>
    change -e.velocity 0 + ps.negate.velocitySum = -(e.velocity 0 + ps.velocitySum)
    rw [ih, neg_add]

theorem negate_atIndex {k : ℝ} {ls : List ℝ} (ps : Pendants k ls) (i : Fin ls.length) :
    ps.negate.atIndex i = (ps.atIndex i).negate := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons e ps ih => exact Fin.cases rfl ih i

end Pendants

theorem ModePoint.pathDistance_comm {last : ℝ} {xs : List Attachment} (p q : ModePoint last xs) :
    p.pathDistance q = q.pathDistance p := by
  by_cases he : p.position = q.position ∧ p.pendantIndex = q.pendantIndex
  · have he' := And.intro he.1.symm he.2.symm
    rw [ModePoint.pathDistance, ModePoint.pathDistance, ite_eq_left he, ite_eq_left he', abs_sub_comm]
  · have he' : ¬ (q.position = p.position ∧ q.pendantIndex = p.pendantIndex) :=
      fun h => he ⟨h.1.symm, h.2.symm⟩
    rw [ModePoint.pathDistance, ModePoint.pathDistance, ite_eq_right he, ite_eq_right he',
      abs_sub_comm q.position p.position]
    ring

namespace SpinalMode

variable {k last : ℝ} {xs : List Attachment}

def negate : {xs : List Attachment} → SpinalMode k last xs → SpinalMode k last xs
  | _, .finish e => .finish e.negate
  | _, .cons e ps m => .cons e.negate ps.negate m.negate

theorem negate_initial (m : SpinalMode k last xs) :
    m.negate.initial = (-m.initial.1, -m.initial.2) := by
  cases m <;> rfl

theorem negate_satisfies (m : SpinalMode k last xs) (hm : m.satisfies) : m.negate.satisfies := by
  induction m with
  | finish e => exact neg_eq_zero.mpr hm
  | @cons g ls rest e ps m ih =>
    have hc : m.negate.initial.1 = -e.value g := by
      rw [negate_initial]
      exact congrArg Neg.neg hm.1
    have hv : m.negate.initial.2 + ps.negate.velocitySum = -e.velocity g := by
      rw [negate_initial, ps.negate_velocitySum]
      change -m.initial.2 + -ps.velocitySum = -e.velocity g
      rw [← neg_add]
      exact congrArg Neg.neg hm.2.2.1
    exact ⟨hc, ps.negate_satisfies hm.2.1, hv, ih hm.2.2.2⟩

theorem negate_cutState (m : SpinalMode k last xs) (p : SpineCut last xs) :
    m.negate.cutState p = (-(m.cutState p).1, -(m.cutState p).2) := by
  induction m with
  | finish e => cases p; rfl
  | cons e ps m ih =>
    cases p with
    | here t ht => rfl
    | next p => exact ih p

theorem negate_valueAt (m : SpinalMode k last xs) (p : ModePoint last xs) :
    m.negate.valueAt p = -m.valueAt p := by
  induction p with
  | spine p => rw [valueAt_spine, valueAt_spine, negate_cutState]
  | @pendant g ls rest hg i s hs =>
    cases m with
    | cons e ps m =>
      change (ps.negate.atIndex i).value s = -((ps.atIndex i).value s)
      rw [ps.negate_atIndex]
      rfl
  | later p ih =>
    cases m with
    | cons e ps m => exact ih m

theorem strict_first_mode_all_extrema (m : SpinalMode k last xs) (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (hfit : FitsAlong (totalLength last xs) 0 xs)
    (hmin : IsLeast (Frequencies last xs) k) (hk : k < Real.pi / totalLength last xs)
    (hm : m.satisfies) (hN : m.initial.2 = 0) (hn : ¬m.allZero)
    (p q : ModePoint last xs) (hp : ∀ r, m.valueAt r ≤ m.valueAt p)
    (hq : ∀ r, m.valueAt q ≤ m.valueAt r) : p.pathDistance q = totalLength last xs := by
  have hD := totalLength_pos _ _ hlast hg
  have hf := hfit.fits
  have hk' : k ∈ Ioo 0 (Real.pi / totalLength last xs) := ⟨hmin.1.1, hk⟩
  have hroot := subthreshold_least_root hlast hg hD hf hmin hk
  have hM : m.initial.1 ≠ 0 := fun hz => hn (m.allZero_of_initial_zero hm hlast hg
    (fun e he l hl => (hf e he l hl).1)
    (fun e he l hl => (Layout.cos_pos_of_fits hD hk' (hf e he l hl)).ne') (Prod.ext hz hN))
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · have hN' : m.negate.initial.2 = 0 := by rw [negate_initial, hN, neg_zero]
    have hM' : 0 < m.negate.initial.1 := by rw [negate_initial]; exact neg_pos.mpr hneg
    have he := m.negate.strict_extrema hlast hg hfit hroot (m.negate_satisfies hm) hN' hM'
    have hp' (r : ModePoint last xs) : m.negate.valueAt p ≤ m.negate.valueAt r := by
      simpa only [negate_valueAt] using neg_le_neg (hp r)
    have hq' (r : ModePoint last xs) : m.negate.valueAt r ≤ m.negate.valueAt q := by
      simpa only [negate_valueAt] using neg_le_neg (hq r)
    exact (p.pathDistance_comm q).trans (he.2.2.2 q p hq' hp').2
  · exact ((m.strict_extrema hlast hg hfit hroot hm hN hpos).2.2.2 p q hp hq).2

end SpinalMode
end Pineda42339
