/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Midpoint
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Midpoint. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Strict

noncomputable section

open Set

namespace Pineda42339

namespace CauchyEdge

private theorem reverse_mem {l t : ℝ} (ht : t ∈ Icc 0 l) : l - t ∈ Icc 0 l :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

def reverse {k l : ℝ} (e : CauchyEdge k l) : CauchyEdge k l where
  value t := e.value (l - t)
  velocity t := -e.velocity (l - t)
  valueDeriv t ht := by
    have hd : HasDerivWithinAt (fun s : ℝ => l - s) (-1) (Icc 0 l) t :=
      ((hasDerivAt_id t).const_sub l).hasDerivWithinAt
    convert (e.valueDeriv (l - t) (reverse_mem ht)).comp t hd (fun s hs => reverse_mem hs)
      using 1 <;> first | rfl | ring
  velocityDeriv t ht := by
    have hd : HasDerivWithinAt (fun s : ℝ => l - s) (-1) (Icc 0 l) t :=
      ((hasDerivAt_id t).const_sub l).hasDerivWithinAt
    convert ((e.velocityDeriv (l - t) (reverse_mem ht)).comp t hd
      (fun s hs => reverse_mem hs)).neg using 1 <;> first | rfl | ring

@[simp] theorem reverse_start {k l : ℝ} (e : CauchyEdge k l) :
    e.reverse.state 0 = reflectState (e.state l) := by
  simp [reverse, state, reflectState]

@[simp] theorem reverse_end {k l : ℝ} (e : CauchyEdge k l) :
    e.reverse.state l = reflectState (e.state 0) := by
  simp [reverse, state, reflectState]

end CauchyEdge

namespace Pendants

def ofIndexed {k : ℝ} : (ls : List ℝ) → ((i : Fin ls.length) → CauchyEdge k ls[i]) → Pendants k ls
  | [], _ => .nil
  | _ :: ls, e => .cons (e 0) (ofIndexed ls fun i => e i.succ)

theorem atIndex_ofIndexed {k : ℝ} {ls : List ℝ} (e : (i : Fin ls.length) → CauchyEdge k ls[i])
    (i : Fin ls.length) : (ofIndexed ls e).atIndex i = e i := by
  induction ls with
  | nil => exact Fin.elim0 i
  | cons l ls ih =>
      refine Fin.cases rfl (fun j => ?_) i
      exact ih _ j

theorem satisfies_of_indexed {k U : ℝ} {ls : List ℝ} (p : Pendants k ls)
    (h : ∀ i, (p.atIndex i).value 0 = U ∧ (p.atIndex i).velocity ls[i] = 0) : p.satisfies U := by
  induction p with
  | nil => trivial
  | cons e p ih => exact ⟨(h 0).1, (h 0).2, ih (fun i => h i.succ)⟩

end Pendants

namespace Midpoint

abbrev Leg (ls : List ℝ) := Fin (ls.length + 2)

def leftLeg {ls : List ℝ} : Leg ls := 0
def rightLeg {ls : List ℝ} : Leg ls := (0 : Fin (ls.length + 1)).succ
def pendantLeg {ls : List ℝ} (i : Fin ls.length) : Leg ls := i.succ.succ

def length (h : ℝ) (ls : List ℝ) : Leg ls → ℝ :=
  Fin.cases h (Fin.cases h (fun i : Fin ls.length => ls[i]))

@[simp] theorem length_left (h : ℝ) (ls : List ℝ) : length h ls leftLeg = h := rfl
@[simp] theorem length_right (h : ℝ) (ls : List ℝ) : length h ls rightLeg = h := rfl
@[simp] theorem length_pendant (h : ℝ) (ls : List ℝ) (i : Fin ls.length) :
    length h ls (pendantLeg i) = ls[i] := rfl

private theorem left_ne_right {ls : List ℝ} : (leftLeg : Leg ls) ≠ rightLeg := by
  intro he
  have hv := congrArg Fin.val he
  change (0 : ℕ) = 1 at hv
  omega

theorem length_fit {h : ℝ} {ls : List ℝ} (hh : 0 < h) (hl : ∀ l ∈ ls, l ∈ Ioc 0 h) :
    ∀ i, length h ls i ∈ Ioc 0 h := by
  intro i
  refine Fin.cases ⟨hh, le_rfl⟩ (Fin.cases ⟨hh, le_rfl⟩ (fun j => ?_)) i
  exact hl _ (List.getElem_mem j.isLt)

def edges {k h : ℝ} {ls : List ℝ} (e f : CauchyEdge k h) (ps : Pendants k ls) :
    (i : Leg ls) → CauchyEdge k (length h ls i) :=
  Fin.cases e.reverse (Fin.cases f ps.atIndex)

def amplitude {k h : ℝ} {ls : List ℝ} (e f : CauchyEdge k h) (ps : Pendants k ls)
    (i : Leg ls) : ℝ := -(edges e f ps i).velocity 0

theorem star_coordinates {k h : ℝ} {ls : List ℝ} (e f : CauchyEdge k h) (ps : Pendants k ls)
    (hh : 0 < h) (hl : ∀ l ∈ ls, 0 < l) (hN : e.velocity 0 = 0)
    (hm : (SpinalMode.cons e ps (.finish f)).satisfies) :
    StarMode (length h ls) k (e.value h) (amplitude e f ps) ∧
      ∀ (i : Leg ls) s, s ∈ Icc 0 (length h ls i) →
        (edges e f ps i).value s = legValue k (e.value h) (amplitude e f ps i) s := by
  have hstart (i : Leg ls) : (edges e f ps i).value 0 = e.value h := by
    refine Fin.cases ?_ (Fin.cases hm.1 (fun j => (ps.matches_atIndex hm.2.1 j).1)) i
    change e.value (h - 0) = e.value h
    rw [sub_zero]
  have hend (i : Leg ls) : (edges e f ps i).velocity (length h ls i) = 0 := by
    refine Fin.cases ?_ (Fin.cases hm.2.2.2 (fun j => (ps.matches_atIndex hm.2.1 j).2)) i
    change -e.velocity (h - h) = 0
    simp [hN]
  have hpos (i : Leg ls) : 0 < length h ls i :=
    Fin.cases hh (Fin.cases hh (fun j => hl _ (List.getElem_mem j.isLt))) i
  have hstate (i : Leg ls) s (hs : s ∈ Icc 0 (length h ls i)) :
      (edges e f ps i).state s = edgeProfile k (e.value h, -amplitude e f ps i) s := by
    rw [(edges e f ps i).state_eq_profile (hpos i) hs]
    congr 1
    exact Prod.ext (hstart i) (by simp [amplitude, CauchyEdge.state])
  refine ⟨⟨?_, fun i => ?_⟩, fun i s hs => ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change -(-e.velocity (h - 0)) + (-f.velocity 0 + ∑ i : Fin ls.length, -(ps.atIndex i).velocity 0) = 0
    rw [Finset.sum_neg_distrib, ← ps.velocitySum_eq_sum, sub_zero]
    have hK : f.velocity 0 + ps.velocitySum = e.velocity h := hm.2.2.1
    linarith
  · exact (congrArg Prod.snd (hstate i _ ⟨(hpos i).le, le_rfl⟩)).symm.trans (hend i)
  · rw [legValue_eq_edgeProfile]
    exact congrArg Prod.fst (hstate i s hs)

theorem mode_from_star {k h β : ℝ} {ls : List ℝ} {A : Leg ls → ℝ}
    (hm : StarMode (length h ls) k β A) :
    ∃ m : SpinalMode k h [(h, ls)], m.initial.2 = 0 ∧ m.satisfies ∧
      m.initial.1 = legValue k β (A leftLeg) h := by
  let e (i : Leg ls) := CauchyEdge.ofState k (length h ls i) (β, -A i)
  let ps := Pendants.ofIndexed ls (fun i => e (pendantLeg i))
  let m : SpinalMode k h [(h, ls)] := .cons (e leftLeg).reverse ps (.finish (e rightLeg))
  have hstart (i : Leg ls) : (e i).state 0 = (β, -A i) := CauchyEdge.ofState_start ..
  have hend (i : Leg ls) : (e i).velocity (length h ls i) = 0 := hm.2 i
  have hp (i : Fin ls.length) : ps.atIndex i = e (pendantLeg i) :=
    Pendants.atIndex_ofIndexed _ _
  have hsv : ps.velocitySum = -(∑ i : Fin ls.length, A (pendantLeg i)) := by
    rw [ps.velocitySum_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (fun ed : CauchyEdge k ls[i] => ed.velocity 0) (hp i)).trans
      (congrArg Prod.snd (hstart (pendantLeg i)))
  have hleftEnd : (e leftLeg).reverse.state h = (β, A leftLeg) := by
    change (e leftLeg).reverse.state (length h ls leftLeg) = _
    rw [CauchyEdge.reverse_end, hstart]
    simp [reflectState]
  have hleftStart : (e leftLeg).reverse.state 0 = reflectState ((e leftLeg).state h) :=
    CauchyEdge.reverse_start _
  have hK : A leftLeg + (A rightLeg + ∑ i : Fin ls.length, A (pendantLeg i)) = 0 := by
    have hs := hm.1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    exact hs
  refine ⟨m, ?_, ⟨?_, ?_, ?_, hend rightLeg⟩, ?_⟩
  · change ((e leftLeg).reverse.state 0).2 = 0
    rw [hleftStart]
    change -(e leftLeg).velocity h = 0
    exact neg_eq_zero.mpr (hend leftLeg)
  · exact (congrArg Prod.fst (hstart rightLeg)).trans (congrArg Prod.fst hleftEnd).symm
  · apply Pendants.satisfies_of_indexed
    intro i
    rw [hp i]
    exact ⟨(congrArg Prod.fst (hstart (pendantLeg i))).trans
      (congrArg Prod.fst hleftEnd).symm, hend (pendantLeg i)⟩
  · change (e rightLeg).velocity 0 + ps.velocitySum = ((e leftLeg).reverse.state h).2
    rw [hsv, hleftEnd]
    have hr := congrArg Prod.snd (hstart rightLeg)
    change (e rightLeg).velocity 0 = -A rightLeg at hr
    rw [hr]
    change -A rightLeg + -(∑ i : Fin ls.length, A (pendantLeg i)) = A leftLeg
    linarith
  · change ((e leftLeg).reverse.state 0).1 = _
    rw [hleftStart, legValue_eq_edgeProfile]
    rfl

theorem least_frequency {h : ℝ} {ls : List ℝ} (hh : 0 < h)
    (hl : ∀ l ∈ ls, l ∈ Ioc 0 h) :
    IsLeast (SpinalMode.Frequencies h [(h, ls)]) (Real.pi / (h + h)) := by
  obtain ⟨A, hA, _, hs⟩ := exists_midpoint_star_mode hh (length h ls)
    (left_ne_right (ls := ls)) (length_left h ls) (length_right h ls)
  obtain ⟨m, hN, hm, hinit⟩ := mode_from_star hs
  have hkh : Real.pi / (h + h) * h = Real.pi / 2 := by
    field_simp [hh.ne']
    ring
  have hM : m.initial.1 = 1 := by
    rw [hinit, hA]
    simp [legValue, hkh]
  have hg : ∀ e ∈ [(h, ls)], 0 < e.1 := by simp [hh]
  have hfit : Fits (totalLength h [(h, ls)]) [(h, ls)] := by
    intro e he l hp
    rw [List.mem_singleton.mp he] at hp
    obtain ⟨hp0, hp1⟩ := hl l hp
    change l ∈ Ioc 0 ((h + h) / 2)
    exact ⟨hp0, by linarith⟩
  refine ⟨⟨div_pos Real.pi_pos (add_pos hh hh), m, hN, hm, fun hz => ?_⟩, ?_⟩
  · have hz' := m.initial_value_zero_of_allZero hh hg hz
    linarith
  · intro k hk
    by_contra! hlt
    have hroot := (subthreshold_kirchhoff_iff_neumann_root hh hg (add_pos hh hh) hfit
      ⟨hk.1, hlt⟩).1 hk.2
    rw [midpoint_no_subthreshold_roots hh hl] at hroot
    exact hroot

end Midpoint
end Pineda42339
