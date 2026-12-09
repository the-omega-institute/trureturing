/- GID: D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.claim; result=D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.result; claim=D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.claim
   digest: A six-colour necklace refutes the exactly-once flipping bound of the colour count plus two cuts. -/

import D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Basic.ExistsUnique
import Mathlib.Order.Fin.Basic

/-!
The first part of Question 4.11 in Alon, Grabarz, Grytczuk and Więcławska,
*Fair splitting of necklaces with valued beads*, arXiv:2612.09956v1.

admission_basis: open-problem-resolution (#42000, Refuted).
proof_shape: result = content. The local census forces a four-cut visit in each block.
escape_witness: three_block_obstruction. The cut cap aligns the endpoint labels at each visit,
and the unique flip of each bead makes the three visits incompatible.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FairDivision.Necklace.NecklaceExactlyOnceCutBound

open FairCompletions NecklaceFlipWalk
open scoped BigOperators symmDiff

/-- Every open necklace with `k` occurring colours of even multiplicity has an exactly-once
flipping sequence of fair bisections with at most `k + 2` cuts in every row. The last row is
the complement of the first. The graph edge exchanges two opposite-side beads of one colour. -/
def claim : Prop :=
  ∀ (m k : ℕ) (colour : Fin (2 * m) → Fin k),
    Function.Surjective colour →
    (∀ c, Even (fibre colour c).card) →
    ∃ row : Fin (m + 1) → Bisection colour (k + 2),
      row (Fin.last m) = complement (row 0) ∧
      (∀ s : Fin m, (flipGraph colour (k + 2)).Adj (row s.castSucc) (row s.succ)) ∧
      (∀ i : Fin (2 * m), ∃! s : Fin m,
        sign (row s.castSucc).val i ≠ sign (row s.succ).val i)

/-! The ten-bead block from Proposition 4.9 and Figure 10. -/

/-- The word `aaaaaabbaa`. Positions in Lean are zero-based. -/
private def gadgetColour (i : Fin 10) : Fin 2 := if i = 6 ∨ i = 7 then 1 else 0

/-- The seven rows with at most three cuts in Figure 10, with `AB` at beads 7 and 8. -/
private def qRow (q : Fin 7) : Assignment 10 :=
  match q.val with
  | 0 => {0, 1, 2, 3, 6}
  | 1 => {0, 1, 2, 5, 6}
  | 2 => {0, 1, 4, 5, 6}
  | 3 => {0, 3, 4, 5, 6}
  | 4 => {2, 3, 4, 5, 6}
  | 5 => {3, 4, 5, 6, 9}
  | _ => {4, 5, 6, 8, 9}

/-- The two-cut row `BBAAAAABBB` with `AB` at beads 7 and 8. -/
private def twoCutRow : Assignment 10 := qRow 4

private def tableRow : Bool → Fin 7 → Assignment 10
  | false, q => qRow q
  | true, q => (qRow q)ᶜ

private theorem gadget_even_fibres : ∀ c : Fin 2, Even (fibre gadgetColour c).card := by
  intro c
  fin_cases c <;> first | exact ⟨4, by decide⟩ | exact ⟨1, by decide⟩

private theorem rare_signs_differ {A : Assignment 10} (h : Fair gadgetColour A) :
    sign A 6 ≠ sign A 7 := by
  have hfibre : fibre gadgetColour 1 = ({6, 7} : Assignment 10) := by decide
  have hfilter : plusIn gadgetColour 1 A = ({6, 7} : Assignment 10).filter (· ∈ A) := by
    rw [← hfibre]
    ext i
    simp only [plusIn, Finset.mem_filter, mem_fibre, and_comm]
  have hcount : (plusIn gadgetColour 1 A).card = 1 :=
    ((fair_iff_card_plus_eq_half gadget_even_fibres).mp h 1).trans (by decide)
  rw [hfilter] at hcount
  by_cases h6 : (6 : Fin 10) ∈ A <;> by_cases h7 : (7 : Fin 10) ∈ A
  · have hpair : ({6, 7} : Assignment 10).filter (· ∈ A) = {6, 7} := by
      simp [Finset.filter_insert, Finset.filter_singleton, h6, h7]
    have hne : (6 : Fin 10) ≠ 7 := by decide
    rw [hpair, Finset.card_pair hne] at hcount
    omega
  · simp [sign, h6, h7]
  · simp [sign, h6, h7]
  · simp [Finset.filter_insert, Finset.filter_singleton, h6, h7] at hcount

private theorem sign_complement (A : Assignment 10) (i : Fin 10) :
    sign Aᶜ i = !(sign A i) := by
  by_cases h : i ∈ A <;> simp [sign, Finset.mem_compl, h]

private def normalizedRow (a b c d e f g h : Bool) : Assignment 10 :=
  Finset.univ.filter fun i => ([a, b, c, d, e, f, true, false, g, h][i.val]?).getD false

private abbrev NormalizedCensus (A : Assignment 10) : Prop :=
  2 ≤ cuts A ∧ (cuts A = 2 → A = twoCutRow) ∧ (cuts A ≤ 3 → ∃ q : Fin 7, A = qRow q)

-- The mandatory cut fixes two signs. Each `decide` checks sixteen remaining words.
set_option maxHeartbeats 1200000 in
private theorem normalized_census (a b c d : Bool) :
    ∀ e f g h : Bool, (plusIn gadgetColour 0 (normalizedRow a b c d e f g h)).card = 4 →
      NormalizedCensus (normalizedRow a b c d e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem census_of_normalized {A : Assignment 10} (h : Fair gadgetColour A)
    (h6 : sign A 6 = true) (h7 : sign A 7 = false) : NormalizedCensus A := by
  have hrow : A = normalizedRow (sign A 0) (sign A 1) (sign A 2) (sign A 3)
      (sign A 4) (sign A 5) (sign A 8) (sign A 9) := by
    ext i
    have hi : i ∈ A ↔ sign A i = true := by simp [sign]
    simp only [normalizedRow, Finset.mem_filter, Finset.mem_univ, true_and, hi]
    fin_cases i <;> first
      | rfl
      | simp [h6, h7]
  have hcount : (plusIn gadgetColour 0 A).card = 4 :=
    ((fair_iff_card_plus_eq_half gadget_even_fibres).mp h 0).trans (by decide)
  have hc := normalized_census (sign A 0) (sign A 1) (sign A 2) (sign A 3)
    (sign A 4) (sign A 5) (sign A 8) (sign A 9)
  rw [← hrow] at hc
  exact hc hcount

private theorem fair_census {A : Assignment 10} (h : Fair gadgetColour A) :
    2 ≤ cuts A ∧ (cuts A = 2 → A = twoCutRow ∨ A = twoCutRowᶜ) ∧
      (cuts A ≤ 3 → ∃ s q, A = tableRow s q) := by
  cases h6 : sign A 6 <;> cases h7 : sign A 7
  · exact (rare_signs_differ h (h6.trans h7.symm)).elim
  · have hC := census_of_normalized (fair_compl h)
      (by simp [sign_complement, h6]) (by simp [sign_complement, h7])
    unfold NormalizedCensus at hC
    rw [cuts_compl] at hC
    obtain ⟨hmin, htwo, hsmall⟩ := hC
    refine ⟨hmin, fun hc => Or.inr ?_, fun hc => ?_⟩
    · simpa only [compl_compl] using
        congrArg (fun B : Assignment 10 => Bᶜ) (htwo hc)
    · obtain ⟨q, hq⟩ := hsmall hc
      refine ⟨true, q, ?_⟩
      simpa only [tableRow, compl_compl] using congrArg (fun B : Assignment 10 => Bᶜ) hq
  · obtain ⟨hmin, htwo, hsmall⟩ := census_of_normalized h h6 h7
    refine ⟨hmin, fun hc => Or.inl (htwo hc), fun hc => ?_⟩
    obtain ⟨q, hq⟩ := hsmall hc
    exact ⟨false, q, hq⟩
  · exact (rare_signs_differ h (h6.trans h7.symm)).elim

private theorem two_le_cuts {A : Assignment 10} (h : Fair gadgetColour A) : 2 ≤ cuts A :=
  (fair_census h).1

private theorem fair_two_cut_row {A : Assignment 10} (h : Fair gadgetColour A)
    (hc : cuts A = 2) : A = twoCutRow ∨ A = twoCutRowᶜ :=
  (fair_census h).2.1 hc

/-- The Figure 10 scores are `0, 1, 1, 2, 2, 2, 2` in order, and are complement-invariant. -/
private def score (A : Assignment 10) : ℤ :=
  if sign A 1 = sign A 6 then
    if sign A 3 = sign A 6 then 0 else 1
  else 2

private theorem score_complement (A : Assignment 10) : score Aᶜ = score A := by
  unfold score
  simp only [sign_complement]
  cases sign A 1 <;> cases sign A 3 <;> cases sign A 6 <;> rfl

/-- A rare-colour flip contributes `±2`. Other flips contribute at most one in magnitude,
and contribute zero whenever bead 4 stays fixed. -/
private abbrev ScoreChange (A B : Assignment 10) : Prop :=
  (sign A 6 ≠ sign B 6 →
    sign A 3 = sign B 3 ∧ (score B - score A = 2 ∨ score B - score A = -2)) ∧
  (sign A 6 = sign B 6 →
    -1 ≤ score B - score A ∧ score B - score A ≤ 1 ∧
      (sign A 3 = sign B 3 → score B = score A))

-- Fix the first row before deciding the fourteen possible second rows.
set_option maxHeartbeats 1200000 in
private theorem table_score_change (s : Bool) (p : Fin 7) :
    ∀ (t : Bool) (q : Fin 7), (tableRow s p ∆ tableRow t q).card = 2 →
      ScoreChange (tableRow s p) (tableRow t q) := by
  cases s <;> fin_cases p <;> decide

private theorem score_change_of_two_differences {A B : Assignment 10}
    (hA : Fair gadgetColour A) (hAc : cuts A ≤ 3) (hB : Fair gadgetColour B) (hBc : cuts B ≤ 3)
    (hedge : (A ∆ B).card = 2) : ScoreChange A B := by
  obtain ⟨s, p, rfl⟩ := (fair_census hA).2.2 hAc
  obtain ⟨t, q, rfl⟩ := (fair_census hB).2.2 hBc
  exact table_score_change s p t q hedge

/-- An exchange changes exactly the two exchanged positions. -/
private theorem exchange_card_symmDiff {A B : Assignment 10} {i j : Fin 10}
    (hi : i ∈ A) (hj : j ∉ A) (hB : B = insert j (A.erase i)) : (A ∆ B).card = 2 := by
  have hij : i ≠ j := fun heq => hj (heq ▸ hi)
  have hpair : A ∆ B = ({i, j} : Assignment 10) := by
    rw [hB]
    ext x
    by_cases hxi : x = i
    · subst x
      simp [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, hi, hij]
    · by_cases hxj : x = j
      · subst x
        simp [Finset.mem_symmDiff, Finset.mem_insert, hj]
      · simp [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, hxi, hxj]
  rw [hpair, Finset.card_pair hij]

/-- A path to a complementary row, with each bead changing sides once, visits at least four
internal cuts. The path can include stutters from exchanges outside this block. -/
private theorem four_cut_visit (row : ℕ → Assignment 10) (last : ℕ)
    (hfair : ∀ t ≤ last, Fair gadgetColour (row t))
    (hstep : ∀ t < last, row t = row (t + 1) ∨ (row t ∆ row (t + 1)).card = 2)
    (hend : row last = (row 0)ᶜ)
    (honce : ∀ i : Fin 10, ∃! t : ℕ, t < last ∧ sign (row t) i ≠ sign (row (t + 1)) i) :
    ∃ t ≤ last, 4 ≤ cuts (row t) := by
  classical
  by_contra h
  have hsmall (t : ℕ) (ht : t ≤ last) : cuts (row t) ≤ 3 := by
    have hn : ¬ 4 ≤ cuts (row t) := fun hc => h ⟨t, ht, hc⟩
    omega
  have edge (t : ℕ) (ht : t < last) : ScoreChange (row t) (row (t + 1)) := by
    rcases hstep t ht with heq | hedge
    · rw [heq]
      simp [ScoreChange]
    · exact score_change_of_two_differences (hfair t (by omega)) (hsmall t (by omega))
        (hfair (t + 1) (by omega)) (hsmall (t + 1) (by omega)) hedge
  obtain ⟨rare, hrare, hrareUnique⟩ := honce 6
  obtain ⟨fourth, hfourth, hfourthUnique⟩ := honce 3
  have hra := (edge rare hrare.1).1 hrare.2
  have hne : rare ≠ fourth := by
    intro heq
    subst fourth
    exact hfourth.2 hra.1
  have rare_stable (t : ℕ) (ht : t < last) (htr : t ≠ rare) :
      sign (row t) 6 = sign (row (t + 1)) 6 := by
    by_contra hc
    exact htr (hrareUnique t ⟨ht, hc⟩)
  let delta (t : ℕ) : ℤ := score (row (t + 1)) - score (row t)
  have hrareDelta : delta rare = 2 ∨ delta rare = -2 := hra.2
  have hfo := (edge fourth hfourth.1).2 (rare_stable fourth hfourth.1 (Ne.symm hne))
  have hfourthDelta : -1 ≤ delta fourth ∧ delta fourth ≤ 1 := ⟨hfo.1, hfo.2.1⟩
  have delta_zero (t : ℕ) (ht : t < last) (htr : t ≠ rare) (htf : t ≠ fourth) :
      delta t = 0 := by
    have h4 : sign (row t) 3 = sign (row (t + 1)) 3 := by
      by_contra hc
      exact htf (hfourthUnique t ⟨ht, hc⟩)
    change score (row (t + 1)) - score (row t) = 0
    rw [((edge t ht).2 (rare_stable t ht htr)).2.2 h4, sub_self]
  have telescope (n : ℕ) : ∑ t ∈ Finset.range n, delta t = score (row n) - score (row 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [delta]
      omega
  have total : ∑ t ∈ Finset.range last, delta t = delta rare + delta fourth := by
    calc
      _ = ∑ t ∈ Finset.range last,
            ((if t = rare then delta rare else 0) + (if t = fourth then delta fourth else 0)) := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases htr : t = rare
        · subst t
          simp [hne]
        · by_cases htf : t = fourth
          · subst t
            simp [Ne.symm hne]
          · simp [htr, htf, delta_zero t (Finset.mem_range.mp ht) htr htf]
      _ = delta rare + delta fourth := by
        simp [Finset.sum_add_distrib, hrare.1, hfourth.1]
  have htotal := telescope last
  rw [total, hend, score_complement, sub_self] at htotal
  rcases hrareDelta with hr | hr <;> omega

/-! The chronological obstruction for three consecutive blocks. -/

section ThreeBlocks

variable {steps : ℕ} {Bead : Type*}

/-- Each bead changes sign across exactly one adjacent pair of rows. -/
private def ExactlyOnce (row : Fin (steps + 1) → Fin 3 → Bead → Bool) : Prop :=
  ∀ block bead, ∃! step : Fin steps, row step.castSucc block bead ≠ row step.succ block bead

/-- A visit has a high-cut block and two two-cut rows with a common label. -/
private def Visit (cuts : Fin 3 → (Bead → Bool) → ℕ)
    (twoCutRow : Fin 3 → Bool → Bead → Bool)
    (row : Fin 3 → Bead → Bool) (block : Fin 3) : Prop :=
  4 ≤ cuts block (row block) ∧
    ∃ label : Bool, ∀ other, other ≠ block →
      cuts other (row other) = 2 ∧ row other = twoCutRow other label

private theorem exists_change_between (sign : Fin (steps + 1) → Bool)
    {a b : Fin (steps + 1)} (hab : a ≤ b) (hne : sign a ≠ sign b) :
    ∃ step : Fin steps, a.val ≤ step.val ∧ step.val < b.val ∧
      sign step.castSucc ≠ sign step.succ := by
  have findStep (j : ℕ) (hj : j < steps + 1) (haj : a.val ≤ j)
      (hdiff : sign a ≠ sign ⟨j, hj⟩) :
      ∃ step : Fin steps, a.val ≤ step.val ∧ step.val < j ∧
        sign step.castSucc ≠ sign step.succ := by
    induction j with
    | zero =>
      have heq : a = (⟨0, hj⟩ : Fin (steps + 1)) := by
        apply Fin.ext
        change a.val = 0
        omega
      exact (hdiff (congrArg sign heq)).elim
    | succ j ih =>
      let step : Fin steps := ⟨j, by omega⟩
      change sign a ≠ sign step.succ at hdiff
      have haStep : a.val ≤ j := by
        by_contra h
        have heq : a = step.succ := by
          apply Fin.ext
          change a.val = j + 1
          omega
        exact hdiff (congrArg sign heq)
      by_cases hstep : sign step.castSucc = sign step.succ
      · have hdiff' : sign a ≠ sign step.castSucc := fun h => hdiff (h.trans hstep)
        obtain ⟨earlier, hae, hej, he⟩ :=
          ih (Nat.lt_trans (Nat.lt_succ_self j) hj) haStep hdiff'
        exact ⟨earlier, hae, Nat.lt_trans hej (Nat.lt_succ_self j), he⟩
      · exact ⟨step, haStep, Nat.lt_succ_self j, hstep⟩
  exact findStep b.val b.isLt hab hne

private theorem eq_left_or_eq_right (sign : Fin (steps + 1) → Bool)
    (once : ∃! step : Fin steps, sign step.castSucc ≠ sign step.succ)
    {a b c : Fin (steps + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    sign a = sign b ∨ sign b = sign c := by
  by_cases hleft : sign a = sign b
  · exact Or.inl hleft
  · right
    by_contra hright
    obtain ⟨i, _, hib, hi⟩ := exists_change_between sign hab hleft
    obtain ⟨j, hbj, _, hj⟩ := exists_change_between sign hbc hright
    have hij : i = j := once.unique hi hj
    rw [hij] at hib
    exact (Nat.not_lt_of_ge hbj) hib

/-- Three distinct blocks cannot visit in chronological order. Opposite labels
give opposite signs at every bead of a two-cut row. -/
private theorem chronological_visit_contradiction
    {row : Fin (steps + 1) → Fin 3 → Bead → Bool}
    {cuts : Fin 3 → (Bead → Bool) → ℕ} {twoCutRow : Fin 3 → Bool → Bead → Bool}
    (once : ExactlyOnce row)
    (opposite : ∀ block bead, twoCutRow block true bead ≠ twoCutRow block false bead)
    {b₁ b₂ b₃ : Fin 3} (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    {t₁ t₂ t₃ : Fin (steps + 1)} (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃)
    (visit₁ : Visit cuts twoCutRow (row t₁) b₁)
    (visit₂ : Visit cuts twoCutRow (row t₂) b₂)
    (visit₃ : Visit cuts twoCutRow (row t₃) b₃) : False := by
  obtain ⟨high₁, s₁, low₁⟩ := visit₁
  obtain ⟨high₂, s₂, low₂⟩ := visit₂
  obtain ⟨high₃, s₃, low₃⟩ := visit₃
  have stable (block : Fin 3) (bead : Bead) :
      row t₁ block bead = row t₂ block bead ∨ row t₂ block bead = row t₃ block bead :=
    eq_left_or_eq_right (fun t => row t block bead) (once block bead)
      (le_of_lt ht₁₂) (le_of_lt ht₂₃)
  have separated (block : Fin 3) (bead : Bead) {x y : Bool} (hne : x ≠ y) :
      twoCutRow block x bead ≠ twoCutRow block y bead := by
    cases x <;> cases y
    · exact (hne rfl).elim
    · exact (opposite block bead).symm
    · exact opposite block bead
    · exact (hne rfl).elim
  have hs₁₃ : s₁ ≠ s₃ := by
    intro hsame
    obtain ⟨hcut, hfirst⟩ := low₁ b₂ hb₁₂.symm
    have hlast := (low₃ b₂ hb₂₃).2
    have hends : row t₁ b₂ = row t₃ b₂ :=
      hfirst.trans ((congrArg (twoCutRow b₂) hsame).trans hlast.symm)
    have hrows : row t₂ b₂ = row t₁ b₂ := by
      funext bead
      rcases stable b₂ bead with h | h
      · exact h.symm
      · exact h.trans (congrFun hends bead).symm
    have hcounts := congrArg (cuts b₂) hrows
    omega
  have hs₂ : s₂ = s₁ ∨ s₂ = s₃ := by
    cases s₁ <;> cases s₂ <;> cases s₃ <;>
      first
      | exact (hs₁₃ rfl).elim
      | exact Or.inl rfl
      | exact Or.inr rfl
  rcases hs₂ with hs₂₁ | hs₂₃
  · have hne : s₂ ≠ s₃ := fun h => hs₁₃ (hs₂₁.symm.trans h)
    obtain ⟨hcut, hmiddle⟩ := low₂ b₁ hb₁₂
    have hlast := (low₃ b₁ hb₁₃).2
    have hrows : row t₁ b₁ = row t₂ b₁ := by
      funext bead
      have hdiff : row t₂ b₁ bead ≠ row t₃ b₁ bead := by
        rw [hmiddle, hlast]
        exact separated b₁ bead hne
      exact (stable b₁ bead).resolve_right hdiff
    have hcounts := congrArg (cuts b₁) hrows
    omega
  · have hne : s₁ ≠ s₂ := fun h => hs₁₃ (h.trans hs₂₃)
    have hfirst := (low₁ b₃ hb₁₃.symm).2
    obtain ⟨hcut, hmiddle⟩ := low₂ b₃ hb₂₃.symm
    have hrows : row t₂ b₃ = row t₃ b₃ := by
      funext bead
      have hdiff : row t₁ b₃ bead ≠ row t₂ b₃ bead := by
        rw [hfirst, hmiddle]
        exact separated b₃ bead hne
      exact (stable b₃ bead).resolve_left hdiff
    have hcounts := congrArg (cuts b₃) hrows
    omega

/-- The cut count of the three consecutive blocks, including both joins. -/
private def totalCuts (cuts : Fin 3 → (Bead → Bool) → ℕ)
    (first last : Bead) (row : Fin 3 → Bead → Bool) : ℕ :=
  cuts 0 (row 0) + cuts 1 (row 1) + cuts 2 (row 2) +
    (if row 0 last = row 1 first then 0 else 1) +
    (if row 1 last = row 2 first then 0 else 1)

private theorem block_cases (block : Fin 3) : block = 0 ∨ block = 1 ∨ block = 2 := by
  have hbound := block.isLt
  have h : block.val = 0 ∨ block.val = 1 ∨ block.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Apply the chronological obstruction under an eight-cut cap. The cut
decomposition is `totalCuts`, and `evenEndpoints` supplies the endpoint parity
rule at the only two local counts possible during a visit. -/
private theorem three_block_obstruction
    {row : Fin (steps + 1) → Fin 3 → Bead → Bool}
    (cuts : Fin 3 → (Bead → Bool) → ℕ) (twoCutRow : Fin 3 → Bool → Bead → Bool)
    (first last : Bead) (once : ExactlyOnce row)
    (minCuts : ∀ t block, 2 ≤ cuts block (row t block))
    (twoCut : ∀ t block, cuts block (row t block) = 2 →
      row t block = twoCutRow block (row t block first))
    (evenEndpoints : ∀ t block, (cuts block (row t block) = 2 ∨ cuts block (row t block) = 4) →
      row t block first = row t block last)
    (opposite : ∀ block bead, twoCutRow block true bead ≠ twoCutRow block false bead)
    (high : ∀ block, ∃ t, 4 ≤ cuts block (row t block))
    (cap : ∀ t, totalCuts cuts first last (row t) ≤ 8) : False := by
  have makeVisit (t : Fin (steps + 1)) (block : Fin 3)
      (hhigh : 4 ≤ cuts block (row t block)) : Visit cuts twoCutRow (row t) block := by
    let c (b : Fin 3) := cuts b (row t b)
    let join₁ := if row t 0 last = row t 1 first then 0 else 1
    let join₂ := if row t 1 last = row t 2 first then 0 else 1
    have hcap : c 0 + c 1 + c 2 + join₁ + join₂ ≤ 8 := cap t
    have hc₀ : 2 ≤ c 0 := minCuts t 0
    have hc₁ : 2 ≤ c 1 := minCuts t 1
    have hc₂ : 2 ≤ c 2 := minCuts t 2
    have hc : 4 ≤ c block := hhigh
    have hsum : c 0 + c 1 + c 2 = 8 := by
      rcases block_cases block with rfl | rfl | rfl <;> omega
    have hfour : c block = 4 := by
      rcases block_cases block with rfl | rfl | rfl <;> omega
    have htwo (other : Fin 3) (hne : other ≠ block) : c other = 2 := by
      rcases block_cases block with rfl | rfl | rfl <;>
        rcases block_cases other with rfl | rfl | rfl <;>
        first
        | exact (hne rfl).elim
        | omega
    have join₁_eq : row t 0 last = row t 1 first := by
      by_contra h
      have hcost : join₁ = 1 := ite_eq_right h
      omega
    have join₂_eq : row t 1 last = row t 2 first := by
      by_contra h
      have hcost : join₂ = 1 := ite_eq_right h
      omega
    have end_eq (b : Fin 3) : row t b first = row t b last := by
      apply evenEndpoints t b
      by_cases hb : b = block
      · subst b
        exact Or.inr hfour
      · exact Or.inl (htwo b hb)
    have label₀₁ := (end_eq 0).trans join₁_eq
    have label₁₂ := (end_eq 1).trans join₂_eq
    have label_eq (b : Fin 3) : row t b first = row t 0 first := by
      rcases block_cases b with rfl | rfl | rfl
      · rfl
      · exact label₀₁.symm
      · exact (label₀₁.trans label₁₂).symm
    refine ⟨hhigh, row t 0 first, ?_⟩
    intro other hne
    have hcut : cuts other (row t other) = 2 := htwo other hne
    exact ⟨hcut, (twoCut t other hcut).trans (congrArg (twoCutRow other) (label_eq other))⟩
  let time (block : Fin 3) := Classical.choose (high block)
  have htime (block : Fin 3) : 4 ≤ cuts block (row (time block) block) :=
    Classical.choose_spec (high block)
  have visit (block : Fin 3) : Visit cuts twoCutRow (row (time block)) block :=
    makeVisit (time block) block (htime block)
  have distinct {a b : Fin 3} (hne : a ≠ b) : time a ≠ time b := by
    intro heq
    obtain ⟨_, _, low⟩ := visit b
    have htwo := (low a hne).1
    have hfour := htime a
    rw [heq] at hfour
    omega
  have ordered {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (htab : time a < time b) (htbc : time b < time c) : False :=
    chronological_visit_contradiction once opposite hab hac hbc htab htbc
      (visit a) (visit b) (visit c)
  have ne₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have ne₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have ne₁₂ : (1 : Fin 3) ≠ 2 := by decide
  rcases lt_or_gt_of_ne (distinct ne₀₁) with h₀₁ | h₁₀
  · rcases lt_or_gt_of_ne (distinct ne₁₂) with h₁₂ | h₂₁
    · exact ordered ne₀₁ ne₀₂ ne₁₂ h₀₁ h₁₂
    · rcases lt_or_gt_of_ne (distinct ne₀₂) with h₀₂ | h₂₀
      · exact ordered ne₀₂ ne₀₁ ne₁₂.symm h₀₂ h₂₁
      · exact ordered ne₀₂.symm ne₁₂.symm ne₀₁ h₂₀ h₀₁
  · rcases lt_or_gt_of_ne (distinct ne₀₂) with h₀₂ | h₂₀
    · exact ordered ne₀₁.symm ne₁₂ ne₀₂ h₁₀ h₀₂
    · rcases lt_or_gt_of_ne (distinct ne₁₂) with h₁₂ | h₂₁
      · exact ordered ne₁₂ ne₀₁.symm ne₀₂.symm h₁₂ h₂₀
      · exact ordered ne₁₂.symm ne₀₂.symm ne₀₁.symm h₂₁ h₁₀

end ThreeBlocks

/-! Projection to the three ten-bead blocks and the cut count at their joins. -/

/-- The word a⁶b²a² c⁶d²c² e⁶f²e². -/
private def colour (i : Fin 30) : Fin 6 :=
  ([0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    2, 2, 2, 2, 2, 2, 3, 3, 2, 2,
    4, 4, 4, 4, 4, 4, 5, 5, 4, 4] : List (Fin 6))[i.val]'i.isLt

private theorem colour_surjective : Function.Surjective colour := by
  intro c
  fin_cases c <;> decide

private theorem even_fibres : ∀ c, Even (fibre colour c).card := by
  intro c
  fin_cases c <;> first | exact ⟨4, by decide⟩ | exact ⟨1, by decide⟩

private def bead (b : Fin 3) : Fin 10 ↪ Fin 30 where
  toFun i := ⟨b.val * 10 + i.val, by have := b.isLt; have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change b.val * 10 + i.val = b.val * 10 + j.val at hv
    omega

private def blockOf (x : Fin 30) : Fin 3 := ⟨x.val / 10, by have := x.isLt; omega⟩
private def offsetOf (x : Fin 30) : Fin 10 := ⟨x.val % 10, Nat.mod_lt _ (by decide)⟩

private theorem bead_block_offset (x : Fin 30) : bead (blockOf x) (offsetOf x) = x := by
  apply Fin.ext
  change x.val / 10 * 10 + x.val % 10 = x.val
  omega

private theorem block_of_bead (b : Fin 3) (i : Fin 10) : blockOf (bead b i) = b := by
  apply Fin.ext
  change (b.val * 10 + i.val) / 10 = b.val
  have := i.isLt
  omega

private def blockColour (b : Fin 3) (c : Fin 2) : Fin 6 :=
  ⟨2 * b.val + c.val, by have := b.isLt; have := c.isLt; omega⟩

private theorem colour_bead (b : Fin 3) :
    ∀ i, colour (bead b i) = blockColour b (gadgetColour i) := by
  fin_cases b <;> decide

private theorem same_colour_block {x y : Fin 30} (h : colour x = colour y) :
    blockOf x = blockOf y := by
  rw [← bead_block_offset x, ← bead_block_offset y, colour_bead, colour_bead] at h
  apply Fin.ext
  have hv := congrArg Fin.val h
  let c := gadgetColour (offsetOf x)
  let d := gadgetColour (offsetOf y)
  change 2 * (blockOf x).val + c.val = 2 * (blockOf y).val + d.val at hv
  have hc := c.isLt
  have hd := d.isLt
  omega

private def project (b : Fin 3) (A : Assignment 30) : Assignment 10 :=
  Finset.univ.filter fun i => bead b i ∈ A

@[simp] private theorem mem_project (b : Fin 3) (A : Assignment 30) (i : Fin 10) :
    i ∈ project b A ↔ bead b i ∈ A := by
  simp [project]

private theorem sign_project (b : Fin 3) (A : Assignment 30) (i : Fin 10) :
    sign (project b A) i = sign A (bead b i) := by
  simp [sign]

private theorem project_compl (b : Fin 3) (A : Assignment 30) :
    project b Aᶜ = (project b A)ᶜ := by
  ext i
  simp

private theorem map_fibre (b : Fin 3) (c : Fin 2) :
    (fibre gadgetColour c).map (bead b) = fibre colour (blockColour b c) := by
  fin_cases b <;> fin_cases c <;> decide

private theorem project_fair {A : Assignment 30} (h : Fair colour A) (b : Fin 3) :
    Fair gadgetColour (project b A) := by
  intro c
  have hplus : (plusIn gadgetColour c (project b A)).map (bead b) =
      plusIn colour (blockColour b c) A := by
    have filter_eq {n k : ℕ} (f : Fin n → Fin k) (d : Fin k) (S : Assignment n) :
        plusIn f d S = (fibre f d).filter (· ∈ S) := by
      ext i
      simp [plusIn, and_comm]
    rw [filter_eq, filter_eq, ← map_fibre b c, Finset.filter_map]
    congr 1
    ext i
    simp
  have hc := h (blockColour b c)
  rw [← hplus, ← map_fibre b c, ← Finset.map_sdiff, Finset.card_map, Finset.card_map] at hc
  exact hc

private theorem project_step {A B : Bisection colour 8}
    (h : (flipGraph colour 8).Adj A B) (b : Fin 3) :
    project b A.val = project b B.val ∨ (project b A.val ∆ project b B.val).card = 2 := by
  obtain ⟨x, y, hcol, hx, hy, hB⟩ := (flip_graph_adj_iff A B).mp h
  have hblock := same_colour_block hcol
  by_cases hb : blockOf x = b
  · right
    have hx' : bead b (offsetOf x) = x := by rw [← hb, bead_block_offset]
    have hy' : bead b (offsetOf y) = y := by rw [← hb, hblock, bead_block_offset]
    have exchange :
        project b B.val = insert (offsetOf y) ((project b A.val).erase (offsetOf x)) := by
      rw [← hx', ← hy'] at hB
      rw [hB]
      ext i
      simp [Finset.mem_erase, (bead b).apply_eq_iff_eq]
    exact exchange_card_symmDiff
      (by simpa only [mem_project, hx'] using hx)
      (by simpa only [mem_project, hy'] using hy)
      exchange
  · left
    ext i
    have hne_x : bead b i ≠ x := by
      intro he
      exact hb ((congrArg blockOf he).symm.trans (block_of_bead b i))
    have hne_y : bead b i ≠ y := by
      intro he
      exact hb (hblock.trans ((congrArg blockOf he).symm.trans (block_of_bead b i)))
    simp [hB, Finset.mem_erase, hne_x, hne_y]

private def joinCost (a b : Bool) : ℕ := if a = b then 0 else 1

private theorem cut_count_pair (a b : Bool) (tail : List Bool) :
    CutCompletion.cutCount (a :: b :: tail) =
      CutCompletion.cutCount (b :: tail) + joinCost a b := by
  cases a <;> cases b <;> rfl

private theorem cut_count_append (left right : List Bool) :
    CutCompletion.cutCount (left ++ right) =
      CutCompletion.cutCount left + CutCompletion.cutCount right +
        (left.getLast?.bind fun a => right.head?.map (joinCost a)).getD 0 := by
  cases right with
  | nil => simp [CutCompletion.cutCount]
  | cons first tail =>
    induction left with
    | nil => simp [CutCompletion.cutCount]
    | cons a left ih =>
      cases left with
      | nil =>
        simp [cut_count_pair, CutCompletion.cutCount]
      | cons b rest =>
        simp only [List.cons_append, cut_count_pair, List.getLast?_cons_cons] at *
        omega

private theorem word_head (f : Fin 10 → Bool) : (List.ofFn f).head? = some (f 0) := by
  rw [List.ofFn_succ]
  rfl

private theorem word_last (f : Fin 10 → Bool) : (List.ofFn f).getLast? = some (f 9) := by
  rw [List.getLast?_eq_getLast_of_ne_nil (mt List.ofFn_eq_nil_iff.mp (by decide)),
    List.getLast_ofFn_succ]
  rfl

private def rowCuts (_ : Fin 3) (f : Fin 10 → Bool) : ℕ :=
  CutCompletion.cutCount (List.ofFn f)

private theorem cuts_as_blocks (A : Assignment 30) :
    cuts A = totalCuts rowCuts 0 9 (fun b => sign (project b A)) := by
  have hword : List.ofFn (sign A) =
      List.ofFn (sign (project 0 A)) ++
        (List.ofFn (sign (project 1 A)) ++ List.ofFn (sign (project 2 A))) := by
    have projected_sign (b : Fin 3) : sign (project b A) = fun i => sign A (bead b i) :=
      funext (sign_project b A)
    simp only [projected_sign]
    rw [List.ofFn_add (m := 20) (n := 10), List.ofFn_add (m := 10) (n := 10)]
    simp [bead, Fin.natAdd, Fin.castLE, ← Nat.add_assoc]
  rw [cuts, hword, cut_count_append, cut_count_append]
  simp only [List.head?_append, word_head, word_last, Option.bind, Option.map_some,
    Option.getD_some, Option.some_or, totalCuts, rowCuts, joinCost]
  omega

private theorem cut_count_parity (middle : List Bool) (first last : Bool) :
    CutCompletion.cutCount (first :: (middle ++ [last])) % 2 = joinCost first last := by
  induction middle generalizing first with
  | nil => cases first <;> cases last <;> rfl
  | cons next middle ih =>
    simp only [List.cons_append, cut_count_pair]
    rw [Nat.add_mod, ih next]
    cases first <;> cases next <;> cases last <;> rfl

private theorem endpoints_eq_of_even_cuts (f : Fin 10 → Bool)
    (h : rowCuts 0 f = 2 ∨ rowCuts 0 f = 4) : f 0 = f 9 := by
  have hword : List.ofFn f = f 0 ::
      (List.ofFn (fun i : Fin 8 => f ⟨i.val + 1, by have := i.isLt; omega⟩) ++ [f 9]) := by
    conv_lhs => rw [List.ofFn_succ]
    congr 1
  have hpar := cut_count_parity
    (List.ofFn (fun i : Fin 8 => f ⟨i.val + 1, by have := i.isLt; omega⟩)) (f 0) (f 9)
  rw [← hword] at hpar
  change rowCuts 0 f % 2 = joinCost (f 0) (f 9) at hpar
  by_contra hne
  rw [joinCost, ite_eq_right hne] at hpar
  omega

private def twoCutSigns (_ : Fin 3) (label : Bool) : Fin 10 → Bool :=
  if label then sign twoCutRowᶜ else sign twoCutRow

private theorem two_cut_signs {A : Assignment 10} (h : Fair gadgetColour A)
    (hc : cuts A = 2) (b : Fin 3) : sign A = twoCutSigns b (sign A 0) := by
  have hfalse : sign twoCutRow 0 = false := by decide
  have htrue : sign twoCutRowᶜ 0 = true := by decide
  rcases fair_two_cut_row h hc with rfl | rfl
  · simp [twoCutSigns, hfalse]
  · simp [twoCutSigns, htrue]

private theorem two_cut_signs_opposite (b : Fin 3) (i : Fin 10) :
    twoCutSigns b true i ≠ twoCutSigns b false i := by
  change sign twoCutRowᶜ i ≠ sign twoCutRow i
  by_cases hi : i ∈ twoCutRow <;> simp [sign, hi]

private theorem high_visit (row : Fin 16 → Bisection colour 8)
    (hend : row (Fin.last 15) = complement (row 0))
    (hstep : ∀ s : Fin 15, (flipGraph colour 8).Adj (row s.castSucc) (row s.succ))
    (honce : ExactlyOnce (fun t b => sign (project b (row t).val)))
    (b : Fin 3) :
    ∃ t : Fin 16, 4 ≤ cuts (project b (row t).val) := by
  let r (t : ℕ) := project b (row (Fin.ofNat 16 t)).val
  have at_time (t : ℕ) (ht : t < 16) : r t = project b (row ⟨t, ht⟩).val := by
    have hindex : Fin.ofNat 16 t = (⟨t, ht⟩ : Fin 16) := Fin.ext (Nat.mod_eq_of_lt ht)
    simp only [r, hindex]
  have before_step (s : Fin 15) : r s.val = project b (row s.castSucc).val :=
    at_time _ (Nat.lt_succ_of_lt s.isLt)
  have after_step (s : Fin 15) : r (s.val + 1) = project b (row s.succ).val :=
    at_time _ (Nat.succ_lt_succ s.isLt)
  obtain ⟨t, ht, hcuts⟩ := four_cut_visit r 15
    (fun t ht => (at_time t (by omega)).symm ▸ project_fair (row ⟨t, by omega⟩).property.1 b)
    (fun t ht => by
      let s : Fin 15 := ⟨t, ht⟩
      change r s.val = r (s.val + 1) ∨ (r s.val ∆ r (s.val + 1)).card = 2
      rw [before_step, after_step]
      exact project_step (hstep s) b)
    (by
      change project b (row (Fin.last 15)).val = (project b (row 0).val)ᶜ
      rw [hend]
      exact project_compl b (row 0).val)
    (fun i => by
      have changes (s : Fin 15) : sign (r s.val) i ≠ sign (r (s.val + 1)) i ↔
          sign (project b (row s.castSucc).val) i ≠ sign (project b (row s.succ).val) i := by
        rw [before_step, after_step]
      obtain ⟨s, hs, hsUnique⟩ := honce b i
      refine ⟨s.val, ⟨s.isLt, (changes s).mpr hs⟩, ?_⟩
      intro t ht
      exact congrArg Fin.val (hsUnique ⟨t, ht.1⟩ ((changes ⟨t, ht.1⟩).mp ht.2)))
  exact ⟨⟨t, by omega⟩, (at_time t (by omega)) ▸ hcuts⟩

/-- The six-colour necklace admits no exactly-once fair flipping sequence with at most eight cuts
in every row. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨row, hend, hstep, hflip⟩ := h 15 6 colour colour_surjective even_fibres
  let projected (t : Fin 16) (b : Fin 3) := sign (project b (row t).val)
  have hfair (t : Fin 16) (b : Fin 3) :=
    project_fair (row t).property.1 b
  have honce : ExactlyOnce projected := by
    intro b i
    simpa only [projected, sign_project] using hflip (bead b i)
  exact three_block_obstruction rowCuts twoCutSigns 0 9 honce
    (fun t b => two_le_cuts (hfair t b))
    (fun t b hc => two_cut_signs (hfair t b) hc b)
    (fun t b hc => endpoints_eq_of_even_cuts (projected t b) hc)
    two_cut_signs_opposite
    (high_visit row hend hstep honce)
    (fun t => (cuts_as_blocks (row t).val) ▸ (row t).property.2)

#print axioms result

end D5.S3.Combinatorics.FairDivision.Necklace.NecklaceExactlyOnceCutBound
