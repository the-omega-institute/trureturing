/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: Equal integer lower boundaries and the five-facet rule exclude the normalized weight-21 difference. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Integer obstruction in the ordered Q9 frame with center `{0,1,2,3}`.
Masks encode subsets by their binary digits. The lower boundary uses the
increasing-axis exterior sign, rather than unsigned cube incidence. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9IntegerBallObstruction

open scoped BigOperators

/-- Binary masks for subsets of the nine ordered axes. -/
abbrev Mask := Fin 512

/-- The sign for inserting axis `a`: one minus sign per earlier occupied axis. -/
def prefixSign (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | a + 1 => prefixSign m a * if m.testBit a then -1 else 1

/-- Add an absent axis. Only the absent-axis branch is used by the boundary. -/
def addAxis (m : Mask) (a : Fin 9) : Mask :=
  ⟨(m.val + 2 ^ a.val) % 512, Nat.mod_lt _ (by decide)⟩

/-- Delete an occupied axis. Only occupied axes are used in the facet rule. -/
def eraseAxis (m : Mask) (a : Fin 9) : Mask :=
  ⟨m.val - 2 ^ a.val, (Nat.sub_le _ _).trans_lt m.isLt⟩

/-- The genuine signed lower boundary of an integer mask function. -/
def lowerBoundary (f : Mask → ℤ) (m : Mask) : ℤ :=
  ∑ a : Fin 9, if m.val.testBit a.val then 0 else
    prefixSign m.val a.val * f (addAxis m a)

/-- Number of occupied axes. -/
def rank (m : Mask) : ℕ :=
  ((List.range 9).filter fun a => m.val.testBit a).length

/-- Integer ternary coefficients. -/
def Ternary (f : Mask → ℤ) : Prop :=
  ∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1

/-- At each actual quintet, at least one of its five quartet facets is vacant. -/
def NoFullFacet (f : Mask → ℤ) : Prop :=
  ∀ q, rank q = 5 → ∃ a : Fin 9, q.val.testBit a.val = true ∧ f (eraseAxis q a) = 0

/-- Replace inner axis `i` by outer axis `j+4`. -/
def swap (i : Fin 4) (j : Fin 5) : Mask :=
  ⟨15 - 2 ^ i.val + 2 ^ (j.val + 4), by
    have hi : 15 - 2 ^ i.val ≤ 15 := Nat.sub_le ..
    have hj : 2 ^ (j.val + 4) ≤ 256 := by fin_cases j <;> decide
    omega⟩

/-- The swap coefficient in the centered integral lift. -/
def phase (i : Fin 4) : ℤ := (-1) ^ (i.val + 3)

/-- Center coefficient one and the twenty signed one-replacement coefficients;
all other masks have coefficient zero. -/
def centeredWord (m : Mask) : ℤ :=
  if m = 15 then 1 else
    ∑ i : Fin 4, ∑ j : Fin 5, if m = swap i j then phase i else 0

private def quintet (j : Fin 5) : Mask :=
  ⟨15 + 2 ^ (j.val + 4), by
    have hj : 2 ^ (j.val + 4) ≤ 256 := by fin_cases j <;> decide
    omega⟩

private def mixed (i : Fin 3) (j : Fin 5) : Mask :=
  ⟨14 - 2 ^ (i.val + 1) + 2 ^ (j.val + 4), by
    have hi : 14 - 2 ^ (i.val + 1) ≤ 14 := Nat.sub_le ..
    have hj : 2 ^ (j.val + 4) ≤ 256 := by fin_cases j <;> decide
    omega⟩

private theorem phase_unit (i : Fin 4) : phase i = -1 ∨ phase i = 1 := by
  fin_cases i <;> decide

private theorem centered_swap (i : Fin 4) (j : Fin 5) :
    centeredWord (swap i j) = phase i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem zero_difference {f g : Mask → ℤ} (hf : Ternary f) (hg : Ternary g)
    (hm : ∀ m, (g m - f m - centeredWord m) % 3 = 0)
    (m : Mask) (hz : centeredWord m = 0) : g m - f m = 0 := by
  have h := hm m
  rw [hz] at h
  have h1 := hf m
  have h2 := hg m
  omega

private theorem center_cases {f g : Mask → ℤ} (hf : Ternary f) (hg : Ternary g)
    (hm : ∀ m, (g m - f m - centeredWord m) % 3 = 0) :
    g 15 - f 15 = 1 ∨ g 15 - f 15 = -2 := by
  have h := hm 15
  have h1 := hf 15
  have h2 := hg 15
  have hc : centeredWord 15 = 1 := by decide
  rw [hc] at h
  omega

private theorem swap_cases {f g : Mask → ℤ} (hf : Ternary f) (hg : Ternary g)
    (hm : ∀ m, (g m - f m - centeredWord m) % 3 = 0) (i : Fin 4) (j : Fin 5) :
    phase i * (g (swap i j) - f (swap i j)) = 1 ∨
      phase i * (g (swap i j) - f (swap i j)) = -2 := by
  have h := hm (swap i j)
  rw [centered_swap] at h
  have h1 := hf (swap i j)
  have h2 := hg (swap i j)
  rcases phase_unit i with hs | hs <;> rw [hs] at h ⊢ <;> omega

private theorem boundary_difference {f g : Mask → ℤ}
    (hb : lowerBoundary f = lowerBoundary g) (m : Mask) :
    lowerBoundary (fun x => g x - f x) m = 0 := by
  have he : lowerBoundary (fun x => g x - f x) m =
      lowerBoundary g m - lowerBoundary f m := by
    unfold lowerBoundary
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all [mul_sub]
  rw [he, ← congrFun hb m, sub_self]

private theorem pure_row (d : Mask → ℤ) :
    lowerBoundary d 14 = d 15 + ∑ j : Fin 5, phase 0 * d (swap 0 j) := by
  simp only [lowerBoundary, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 1 * d 15 + (0 + (0 + (0 +
      (-1 * d 30 + (-1 * d 46 + (-1 * d 78 + (-1 * d 142 + (-1 * d 270 + 0)))))))) =
    d 15 + (-1 * d 30 + (-1 * d 46 + (-1 * d 78 + (-1 * d 142 + (-1 * d 270 + 0)))))
  simp only [one_mul, zero_add]

private def insideAxis (i : Fin 3) : Fin 9 := ⟨i.val + 1, by omega⟩

set_option maxHeartbeats 2000000 in
-- Check the 135 finite incidences and their exterior signs in the ordered frame.
private theorem mixed_geometry (i : Fin 3) (j : Fin 5) (a : Fin 9) :
    let m := mixed i j
    let q := addAxis m a
    if a = 0 then
      m.val.testBit a.val = false ∧ q = swap i.succ j ∧ prefixSign m.val a.val = 1
    else if a = insideAxis i then
      m.val.testBit a.val = false ∧ q = swap 0 j ∧ prefixSign m.val a.val = phase i.succ
    else m.val.testBit a.val = true ∨ centeredWord q = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> decide

private theorem mixed_row (d : Mask → ℤ)
    (hz : ∀ m, centeredWord m = 0 → d m = 0)
    (hb : ∀ m, lowerBoundary d m = 0) (i : Fin 3) (j : Fin 5) :
    phase 0 * d (swap 0 j) = phase i.succ * d (swap i.succ j) := by
  let m := mixed i j
  have hrow : lowerBoundary d m = d (swap i.succ j) + phase i.succ * d (swap 0 j) := by
    unfold lowerBoundary
    calc
      _ = ∑ a : Fin 9, ((if a = 0 then d (swap i.succ j) else 0) +
          if a = insideAxis i then phase i.succ * d (swap 0 j) else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        have hi0 : insideAxis i ≠ 0 := by
          intro he
          have hh := congrArg Fin.val he
          change i.val + 1 = 0 at hh
          omega
        dsimp only [m]
        by_cases h0 : a = 0
        · subst a
          have ha := mixed_geometry i j 0
          simp only [ite_true] at ha
          rw [ha.1, ha.2.1, ha.2.2]
          simp only [ite_false, Bool.false_eq_true, ite_true, Ne.symm hi0, one_mul, add_zero]
        · by_cases hi : a = insideAxis i
          · subst a
            have ha := mixed_geometry i j (insideAxis i)
            simp only [ite_eq_right hi0, ite_true] at ha
            rw [ha.1, ha.2.1, ha.2.2]
            simp only [Bool.false_eq_true, ite_false, ite_eq_right hi0, ite_true, zero_add]
          · have ha := mixed_geometry i j a
            simp only [ite_eq_right h0, ite_eq_right hi] at ha
            rcases ha with hb' | hc
            · simp only [hb', ite_true, ite_eq_right h0, ite_eq_right hi, zero_add]
            · simp only [hz _ hc, mul_zero, ite_self, ite_eq_right h0, ite_eq_right hi, zero_add]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hb] at hrow
  have hphase : phase 0 = -1 := by decide
  rcases phase_unit i.succ with hi | hi <;> rw [hi] at hrow ⊢ <;> rw [hphase] <;> omega

private theorem quintet_facets (j : Fin 5) (a : Fin 9)
    (ha : (quintet j).val.testBit a.val = true) :
    eraseAxis (quintet j) a = 15 ∨
      ∃ i : Fin 4, eraseAxis (quintet j) a = swap i j := by
  revert ha
  fin_cases j <;> fin_cases a <;> decide

private theorem no_column {f : Mask → ℤ} (hf : NoFullFacet f) (j : Fin 5)
    (hc : f 15 ≠ 0) (hs : ∀ i : Fin 4, f (swap i j) ≠ 0) : False := by
  have hr : rank (quintet j) = 5 := by fin_cases j <;> decide
  obtain ⟨a, ha, hzero⟩ := hf (quintet j) hr
  rcases quintet_facets j a ha with he | ⟨i, he⟩
  · exact hc (he ▸ hzero)
  · exact hs i (he ▸ hzero)

private theorem both_occupied {f g : Mask → ℤ} (hf : Ternary f) (hg : Ternary g)
    (i : Fin 4) (j : Fin 5)
    (h : phase i * (g (swap i j) - f (swap i j)) = -2) :
    f (swap i j) ≠ 0 ∧ g (swap i j) ≠ 0 := by
  have h1 := hf (swap i j)
  have h2 := hg (swap i j)
  rcases phase_unit i with hs | hs <;> rw [hs] at h <;> constructor <;> omega

/-- Two ternary integer fillings with the same actual signed lower boundary,
each missing a facet at every quintet, cannot differ modulo three by the
centered weight-21 word. This excludes its normalized orbit representative;
it makes no assertion about the separate weight gap or a distance of 27. -/
theorem normalized_weight21_obstruction (f g : Mask → ℤ)
    (hf : Ternary f) (hg : Ternary g)
    (hb : lowerBoundary f = lowerBoundary g)
    (hff : NoFullFacet f) (hgf : NoFullFacet g) :
    ¬ (∀ m, (g m - f m - centeredWord m) % 3 = 0) := by
  intro hm
  let d : Mask → ℤ := fun x => g x - f x
  have hz : ∀ m, centeredWord m = 0 → d m = 0 := zero_difference hf hg hm
  have hd : ∀ m, lowerBoundary d m = 0 := boundary_difference hb
  have hp := pure_row d
  rw [hd] at hp
  have hc := center_cases hf hg hm
  have hcol : ∃ j : Fin 5, phase 0 * d (swap 0 j) = -2 := by
    by_contra hn
    have hall (j : Fin 5) : phase 0 * d (swap 0 j) = 1 := by
      exact (swap_cases hf hg hm 0 j).resolve_right (fun h => hn ⟨j, h⟩)
    simp_rw [hall] at hp
    norm_num at hp
    dsimp only [d] at hp
    omega
  obtain ⟨j, hj⟩ := hcol
  have hchanges (i : Fin 4) : phase i * d (swap i j) = -2 := by
    induction i using Fin.cases with
    | zero => exact hj
    | succ i => exact (mixed_row d hz hd i j).symm.trans hj
  have hocc (i : Fin 4) : f (swap i j) ≠ 0 ∧ g (swap i j) ≠ 0 :=
    both_occupied hf hg i j (hchanges i)
  by_cases hcenter : f 15 = 0
  · have hgcenter : g 15 ≠ 0 := by omega
    exact no_column hgf j hgcenter (fun i => (hocc i).2)
  · exact no_column hff j hcenter (fun i => (hocc i).1)

end Q9IntegerBallObstruction
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
