/- GID: D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSixPartCorrection
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergSevenPart]
   utility: none
   digest: Disjoint saturated correction chains in the cut lattice for six-part compositions. -/

import D5.S3.Combinatorics.Compositions.PrellbergSevenPart

/-! For total `n` with `gcd(n,6) = 3`, reserve `n + 1` cuts starting
at rank `3 * s` for each `s ≤ (n - 6) / 3`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergSixPartCorrection

open PrellbergSevenPart (Cut Point gauss_lattice)
open PrellbergFourPart (series)
open CylindricPartition.LiUncuDefs (gauss)
open Polynomial

/-- Disjoint correction chains with their exact ranks and saturated steps.
Coordinatewise increase and a rank increment of one certify a unit step. -/
structure CorrectionChains (n : ℕ) where
  point : (Fin ((n - 6) / 3 + 1) × Fin (n + 1)) ↪ Point 5 (n - 6)
  rank_eq : ∀ u, (∑ i, (point u).val i) = 3 * u.1.val + u.2.val
  step : ∀ (s : Fin ((n - 6) / 3 + 1)) (j : Fin n) (i : Fin 5),
    (point (s, j.castSucc)).val i ≤ (point (s, j.succ)).val i

private def wideCut (a s j : ℕ) : Cut 5 :=
  -- Advance the fifth, fourth, second, and first cuts in that order.
  let d := a - s
  ![j - (2 * d + s), min s (j - 2 * d), s, s + min d (j - d), s + min d j]

private theorem wideCut_lattice {a s j : ℕ} (hs : s ≤ a) (hj : j ≤ 2 * a) :
    Monotone (wideCut a s j) ∧ ∀ i, wideCut a s j i ≤ a := by
  refine ⟨Fin.monotone_iff_le_succ.mpr ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [wideCut]
    all_goals omega
  · intro i
    fin_cases i <;> simp [wideCut] <;> omega

private theorem wideCut_rank {a s j : ℕ} (hs : s ≤ a) (hj : j ≤ 2 * a) :
    (∑ i, wideCut a s j i) = 3 * s + j := by
  simp [wideCut, Fin.sum_univ_succ]
  omega

private theorem wideCut_step (a s : ℕ) {j k : ℕ} (h : j ≤ k) (i : Fin 5) :
    wideCut a s j i ≤ wideCut a s k i := by
  fin_cases i <;> simp [wideCut] <;> omega

private def widePoint {n : ℕ} (hn : 13 ≤ n)
    (u : Fin ((n - 6) / 3 + 1) × Fin (n + 1)) : Point 5 (n - 6) :=
  ⟨wideCut (n - 6) u.1.val u.2.val,
    wideCut_lattice (a := n - 6) (by have := u.1.isLt; omega) (by have := u.2.isLt; omega)⟩

private theorem widePoint_rank {n : ℕ} (hn : 13 ≤ n)
    (u : Fin ((n - 6) / 3 + 1) × Fin (n + 1)) :
    (∑ i, (widePoint hn u).val i) = 3 * u.1.val + u.2.val :=
  wideCut_rank (a := n - 6) (by have := u.1.isLt; omega) (by have := u.2.isLt; omega)

private def wideChains {n : ℕ} (hn : 13 ≤ n) : CorrectionChains n where
  point := ⟨widePoint hn, by
    intro u v h
    have hs : u.1.val = v.1.val := congrArg (fun p : Point 5 (n - 6) => p.val 2) h
    have hr := congrArg (fun p : Point 5 (n - 6) => ∑ i, p.val i) h
    simp only [widePoint_rank] at hr
    exact Prod.ext (Fin.ext hs) (Fin.ext (by omega))⟩
  rank_eq := widePoint_rank hn
  step _ _ i := wideCut_step _ _ (Nat.le_succ _) i

private def baseCut : Fin 2 → Fin 10 → Cut 5 := ![
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, 2],
    ![0, 0, 0, 2, 2], ![0, 0, 0, 2, 3], ![0, 0, 0, 3, 3], ![0, 0, 1, 3, 3],
    ![0, 0, 2, 3, 3], ![0, 0, 3, 3, 3]],
  ![![0, 0, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 2],
    ![1, 1, 1, 2, 2], ![1, 1, 2, 2, 2], ![1, 2, 2, 2, 2], ![2, 2, 2, 2, 2],
    ![2, 2, 2, 2, 3], ![2, 2, 2, 3, 3]]]

private def basePoint (u : Fin 2 × Fin 10) : Point 5 3 := by
  refine ⟨baseCut u.1 u.2, ⟨Fin.monotone_iff_le_succ.mpr ?_, ?_⟩⟩
  · exact (show ∀ (s : Fin 2) (j : Fin 10) (i : Fin 4),
      baseCut s j i.castSucc ≤ baseCut s j i.succ by decide) u.1 u.2
  · exact (show ∀ (s : Fin 2) (j : Fin 10) (i : Fin 5), baseCut s j i ≤ 3 by decide) u.1 u.2

private def baseChains : CorrectionChains 9 where
  point := ⟨basePoint, by
    intro u v h
    have he := congrArg (fun p : Point 5 3 => p.val) h
    exact (show ∀ u v : Fin 2 × Fin 10, baseCut u.1 u.2 = baseCut v.1 v.2 → u = v
      by decide) u v he⟩
  rank_eq u := (show ∀ (s : Fin 2) (j : Fin 10), (∑ i, baseCut s j i) = 3 * s.val + j.val
    by decide) u.1 u.2
  step := by
    change ∀ (s : Fin 2) (j : Fin 9) (i : Fin 5),
      baseCut s j.castSucc i ≤ baseCut s j.succ i
    decide

/-- The correction chains exist for every total in the divisor-three case. -/
def correctionChains (n : ℕ) (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) : CorrectionChains n := by
  by_cases h : n = 9
  · subst n
    exact baseChains
  · have hd := Nat.gcd_dvd_left n 6
    rw [hg] at hd
    have ho : ¬ 2 ∣ n := by
      intro htwo
      have hdiv := Nat.dvd_gcd htwo (by decide : 2 ∣ 6)
      rw [hg] at hdiv
      exact (by decide : ¬ 2 ∣ 3) hdiv
    exact wideChains (by omega)

/-- Cuts outside the disjoint correction chains. -/
abbrev CorrectionChains.Remaining {n : ℕ} (c : CorrectionChains n) :=
  {p : Point 5 (n - 6) // p ∉ Set.range c.point}

noncomputable instance {n : ℕ} (c : CorrectionChains n) : Fintype c.Remaining :=
  Fintype.ofFinite _

private abbrev CorrectionIndex (n : ℕ) := Fin ((n - 6) / 3 + 1) × Fin (n + 1)

private def correctionIndex {n : ℕ} (c : CorrectionChains n) (p : Point 5 (n - 6)) :
    Option (CorrectionIndex n) :=
  (List.finRange _ |>.flatMap fun s => (List.finRange _).map fun j => (s, j)).find?
    fun u => decide (∀ i, (c.point u).val i = p.val i)

private theorem correctionIndex_some {n : ℕ} (c : CorrectionChains n) (p : Point 5 (n - 6))
    {i : CorrectionIndex n} (hi : correctionIndex c p = some i) : c.point i = p := by
  have hp := List.find?_some hi
  exact Subtype.ext (funext (of_decide_eq_true hp))

private theorem correctionIndex_none {n : ℕ} (c : CorrectionChains n) (p : Point 5 (n - 6)) :
    correctionIndex c p = none ↔ p ∉ Set.range c.point := by
  rw [correctionIndex, List.find?_eq_none]
  constructor
  · rintro h ⟨⟨s, j⟩, rfl⟩
    exact h (s, j) (by simp) (by simp)
  · intro h u _ hu
    exact h ⟨u, Subtype.ext (funext (of_decide_eq_true hu))⟩

/-- Assemble all cuts from the indexed correction vertices and their complement.
The inverse searches the finite correction index set. -/
def CorrectionChains.split {n : ℕ} (c : CorrectionChains n) :
    (CorrectionIndex n ⊕ c.Remaining) ≃ Point 5 (n - 6) where
  toFun := Sum.elim c.point Subtype.val
  invFun p :=
    match h : correctionIndex c p with
    | some i => .inl i
    | none => .inr ⟨p, (correctionIndex_none c p).mp h⟩
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only [Sum.elim_inl]
      split
      · rename_i j hj
        rw [c.point.injective (correctionIndex_some c _ hj)]
      · rename_i h
        exact ((correctionIndex_none c _).mp h ⟨i, rfl⟩).elim
    | inr p =>
      have hp := (correctionIndex_none c p.val).mpr p.property
      dsimp only [Sum.elim_inr]
      split
      · rename_i j hj
        rw [hp] at hj
        contradiction
      · rfl
  right_inv p := by
    dsimp
    split
    · rename_i i hi
      exact correctionIndex_some c p hi
    · rfl

/-- The correction chains and the resulting decomposition of the Gaussian rank census. -/
structure CorrectionPartition (n : ℕ) where
  chains : CorrectionChains n
  rank_census : gauss (n - 1) 5 =
    series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 +
      ∑ p : chains.Remaining, (X : ℤ[X]) ^ (∑ i, p.val.val i)

/-- Reserve the divisor-three correction and certify the rank polynomial of the remaining cuts. -/
noncomputable def correctionPartition (n : ℕ) (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    CorrectionPartition n where
  chains := correctionChains n hn hg
  rank_census := by
    classical
    let c := correctionChains n hn hg
    let weight (p : Point 5 (n - 6)) : ℤ[X] := X ^ (∑ i, p.val i)
    change gauss (n - 1) 5 = series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 +
      ∑ p : c.Remaining, weight p.val
    calc
      _ = ∑ p : Point 5 (n - 6), weight p := by
        rw [show n - 1 = (n - 6) + 5 by omega]
        exact gauss_lattice 5 (n - 6)
      _ = (∑ u : Fin ((n - 6) / 3 + 1) × Fin (n + 1), weight (c.point u)) +
          ∑ p : c.Remaining, weight p.val := by
        rw [← c.split.sum_comp weight, Fintype.sum_sum_type]
        rfl
      _ = _ := by
        congr 1
        simp only [weight, c.rank_eq, Fintype.sum_prod_type, series, Finset.sum_mul,
          Finset.mul_sum, pow_add, Nat.mul_comm 3, Nat.mul_one]
        exact Finset.sum_comm

#print axioms correctionPartition

end D5.S3.Combinatorics.Compositions.PrellbergSixPartCorrection
