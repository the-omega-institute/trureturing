/- GID: D5/S3/Combinatorics/Polycubes/OneSplitFillProbe
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OneSplitFillProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.claim; result=D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.result; claim=D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.claim
   digest: A reachable ten-axis rectangle requires two nonconstant gap classes at its optimal ordered probe. -/
import D5.S3.Combinatorics.Polycubes.OrderedFillProbe

set_option autoImplicit false

open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity

namespace D5.S3.Combinatorics.Polycubes.OneSplitFillProbe

private def w : Fin 10 → ℤ := ![2, 2, 10, 10, 10, 10, 11, 11, 42, 42]

private def A := thresholdSigns w 46

private def s₁ : Fin 10 → ℤ := ![1, 1, 1, -1, -1, -1, -1, -1, 1, 1]
private def s₂ : Fin 10 → ℤ := ![-1, -1, 1, 1, 1, 1, 1, 1, 1, -1]
private def s₃ : Fin 10 → ℤ := ![-1, -1, 1, 1, -1, -1, -1, -1, 1, 1]
private def s₄ : Fin 10 → ℤ := ![1, 1, 1, 1, 1, -1, 1, 1, 1, -1]

private theorem members : s₁ ∈ A ∧ s₂ ∈ A ∧ s₃ ∈ A ∧ s₄ ∈ A := by
  unfold A
  simp only [mem_thresholdSigns]
  refine ⟨⟨fun i => ?_, by decide⟩, ⟨fun i => ?_, by decide⟩,
    ⟨fun i => ?_, by decide⟩, ⟨fun i => ?_, by decide⟩⟩ <;> fin_cases i <;> decide

private theorem hA : A.Nonempty := ⟨s₁, members.1⟩

private def x (t : Fin 10 → Fin 11) (i : Fin 10) : ℤ := (t i).val - 5

private theorem coordinate (t : Fin 10 → Fin 11) (i : Fin 10) :
    centered (t i) = 2 * x t i := by
  unfold centered x
  omega

private theorem bounds (t : Fin 10 → Fin 11)
    (_hn : 0 ≤ x t 0) (hm : Monotone (x t)) :
    probeMin A hA (r := 10) t ≤ 12 ∧
    (11 ≤ probeMin A hA (r := 10) t → x t 0 ≠ x t 1 ∧ x t 6 ≠ x t 7) := by
  have read₁ := probeMin_le_dot A hA (r := 10) t members.1
  have read₂ := probeMin_le_dot A hA (r := 10) t members.2.1
  have read₃ := probeMin_le_dot A hA (r := 10) t members.2.2.1
  have read₄ := probeMin_le_dot A hA (r := 10) t members.2.2.2
  have dot (s : Fin 10 → ℤ) : probeDot t s = ∑ i, s i * (2*x t i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (s i * ·) (coordinate t i)
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero] at read₁ read₂ read₃ read₄
  norm_num [s₁, s₂, s₃, s₄] at read₁ read₂ read₃ read₄
  have h₀₁ := hm (show (0 : Fin 10) ≤ 1 by decide)
  have h₁₂ := hm (show (1 : Fin 10) ≤ 2 by decide)
  have h₂₃ := hm (show (2 : Fin 10) ≤ 3 by decide)
  have h₃₄ := hm (show (3 : Fin 10) ≤ 4 by decide)
  have h₄₅ := hm (show (4 : Fin 10) ≤ 5 by decide)
  have h₅₆ := hm (show (5 : Fin 10) ≤ 6 by decide)
  have h₆₇ := hm (show (6 : Fin 10) ≤ 7 by decide)
  have h₇₈ := hm (show (7 : Fin 10) ≤ 8 by decide)
  have h₈₉ := hm (show (8 : Fin 10) ≤ 9 by decide)
  have hlast : x t 9 ≤ 5 := by unfold x; have := (t 9).isLt; omega
  constructor
  · omega
  · intro hscore
    have hlevel : x t 2 = 1 ∨ x t 2 = 2 := by omega
    constructor
    · intro he
      rcases hlevel with hlevel | hlevel <;> omega
    · intro he
      rcases hlevel with hlevel | hlevel <;> omega

private def good : Fin 10 → Fin 11 := ![5, 6, 6, 6, 6, 6, 6, 7, 10, 10]

private theorem witness_values (a b c d q g : ℤ)
    (ha : a ≤ 1) (hb : b = -1 ∨ b = 1)
    (hc : c = -1 ∨ c = 1) (hd : d = -1 ∨ d = 1)
    (hq : q ≤ 2) (hg : g = -2 ∨ g = 0 ∨ g = 2)
    (hcap : 46 ≤ 2*a + 2*b + 20*q + 11*c + 11*d + 42*g) :
    12 ≤ 2*b + 4*q + 2*c + 4*d + 10*g := by omega

private theorem witness_bound (s : Fin 10 → ℤ) (hs : s ∈ A) :
    12 ≤ probeDot good s := by
  have h := (mem_thresholdSigns w 46 s).mp hs
  have v₀ := h.1 0
  have v₁ := h.1 1
  have v₂ := h.1 2
  have v₃ := h.1 3
  have v₄ := h.1 4
  have v₅ := h.1 5
  have v₆ := h.1 6
  have v₇ := h.1 7
  have v₈ := h.1 8
  have v₉ := h.1 9
  let q := (s 2 + s 3 + s 4 + s 5) / 2
  have hsum : 2*q = s 2 + s 3 + s 4 + s 5 := by
    unfold q
    omega
  have hq : q ≤ 2 := by unfold q; omega
  have hg : s 8 + s 9 = -2 ∨ s 8 + s 9 = 0 ∨ s 8 + s 9 = 2 := by omega
  have hcap : 46 ≤ ∑ i, w i * s i := h.2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hcap
  norm_num [w] at hcap
  have hcap' : 46 ≤ 2*s 0 + 2*s 1 + 20*q + 11*s 6 + 11*s 7 + 42*(s 8+s 9) := by
    clear v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
    omega
  have hv := witness_values (s 0) (s 1) (s 6) (s 7) q (s 8+s 9)
    (by omega) v₁.symm v₆.symm v₇.symm hq hg hcap'
  simp only [probeDot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [good]
  clear hcap hcap' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
  omega

/-- A one-split optimum would have any two nonconstant tied pairs in the same gap class. -/
def claim : Prop :=
  ∀ (d k : ℕ) (left right : Fin d → ℕ) (e : Fin k ≃ Axis left right) (D r : ℕ),
    Monotone (marginGap left right ∘ e) → (bilateralAxes left right).card ≤ D →
    ∀ h : (signFamily left right D).Nonempty,
      ∃ t : Axis left right → Fin (r+1),
        (∀ i, 0 ≤ alignedCoordinate t i) ∧ Monotone (alignedCoordinate t ∘ e) ∧
        (∀ i j u v : Fin k,
          marginGap left right (e i) = marginGap left right (e j) →
          marginGap left right (e u) = marginGap left right (e v) →
          alignedCoordinate t (e i) ≠ alignedCoordinate t (e j) →
          alignedCoordinate t (e u) ≠ alignedCoordinate t (e v) →
          marginGap left right (e i) = marginGap left right (e u)) ∧
        probeMin (signFamily left right D) h t = gridLevel (signFamily left right D) h r

private def L : Fin 10 → ℕ := fun _ => 1
private def R : Fin 10 → ℕ := ![3, 3, 11, 11, 11, 11, 12, 12, 43, 43]
private theorem axes : bilateralAxes L R = Finset.univ := by decide
private def e : Fin 10 ≃ Axis L R where
  toFun i := ⟨i, by rw [axes]; exact Finset.mem_univ _⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem gap_eq : marginGap L R ∘ e = w := by
  funext i
  fin_cases i <;> decide

private theorem threshold_eq : 2 * ((108 : ℕ) : ℤ) - baseCapacity L R = 46 := by decide

private theorem hRect : (signFamily L R 108).Nonempty := by
  have haf : feasible L R 108 (fun _ => true) := by unfold feasible; decide
  exact ⟨_, mem_signFamily.mpr ⟨_, haf, rfl⟩⟩

private theorem distance : (bilateralAxes L R).card ≤ 108 := by rw [axes]; decide

private theorem hgap : Monotone (marginGap L R ∘ e) := by
  rw [gap_eq]
  decide

private theorem rect_align (t : Axis L R → Fin 11) :
    probeMin (signFamily L R 108) hRect (r := 10) t =
    probeMin A hA (r := 10) (alignProbe e t) := by
  have hb : (thresholdSigns (marginGap L R ∘ e) (2 * (108 : ℤ) - baseCapacity L R)).Nonempty := by
    rw [gap_eq]
    change (thresholdSigns w (2 * ((108 : ℕ) : ℤ) - baseCapacity L R)).Nonempty
    rw [threshold_eq]
    exact hA
  simpa only [gap_eq, threshold_eq, A] using min_aligned e 108 hRect hb (r := 10) t

private theorem rect_coordinate (t : Axis L R → Fin 11) (i : Fin 10) :
    alignedCoordinate t (e i) = 2 * x (alignProbe e t) i := by
  rw [← coordinate]
  exact (centered_alignIndex (e i) (t (e i))).symm

private theorem rect_order (t : Axis L R → Fin 11)
    (hn : ∀ i, 0 ≤ alignedCoordinate t i) (hm : Monotone (alignedCoordinate t ∘ e)) :
    0 ≤ x (alignProbe e t) 0 ∧ Monotone (x (alignProbe e t)) := by
  constructor
  · have h := hn (e 0)
    rw [rect_coordinate] at h
    omega
  · intro i j hij
    have h := hm hij
    change alignedCoordinate t (e i) ≤ alignedCoordinate t (e j) at h
    rw [rect_coordinate, rect_coordinate] at h
    omega

private theorem score_ge (t : Fin 10 → Fin 11)
    (z : ℤ) (hz : ∀ s ∈ A, z ≤ probeDot (r := 10) t s) :
    z ≤ probeMin A hA (r := 10) t := by
  apply Finset.le_min'
  intro p hp
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
  exact hz s hs

private def unalign (t : Fin 10 → Fin 11) : Axis L R → Fin 11 :=
  fun i => alignIndex i (t (e.symm i))

private theorem aligned_unalign (t : Fin 10 → Fin 11) :
    alignProbe e (unalign t) = t := by
  funext i
  simp [alignProbe, unalign, alignIndex_twice]

private theorem exactScore : gridLevel (signFamily L R 108) hRect 10 = 12 := by
  apply le_antisymm
  · obtain ⟨t, hn, hm, hvalue, _⟩ := ordered_fill_probe e hgap 108 10 hRect distance
    rw [← hvalue, rect_align]
    obtain ⟨hn',hm'⟩ := rect_order t hn hm
    exact (bounds _ hn' hm').1
  · let t := unalign good
    have ht : 12 ≤ probeMin (signFamily L R 108) hRect (r := 10) t := by
      rw [rect_align, aligned_unalign]
      exact score_ge good 12 witness_bound
    exact ht.trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))

/-- One nonconstant gap class cannot attain the full-grid score in the displayed rectangle. -/
theorem result : Not claim := by
  intro h
  obtain ⟨t, hn, hm, hsplit, hvalue⟩ := h 10 10 L R e 108 10 hgap distance hRect
  obtain ⟨hn', hm'⟩ := rect_order t hn hm
  have hs : 11 ≤ probeMin A hA (r := 10) (alignProbe e t) := by
    rw [← rect_align, hvalue, exactScore]
    decide
  have hsplits := (bounds (alignProbe e t) hn' hm').2 hs
  have hh : ∀ i : Fin 10, marginGap L R (e i) = w i := congrFun gap_eq
  have hconstraint := hsplit 0 1 6 7
  simp only [hh, rect_coordinate] at hconstraint
  have hw := hconstraint (by decide) (by decide)
    (fun h => hsplits.1 (by omega)) (fun h => hsplits.2 (by omega))
  exact (show w 0 ≠ w 6 by decide) hw


#print axioms result

end D5.S3.Combinatorics.Polycubes.OneSplitFillProbe
