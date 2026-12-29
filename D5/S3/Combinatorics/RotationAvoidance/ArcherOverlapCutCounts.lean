/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts
   mirror-E: none(waiver:overlap-cut-enumeration)
   anchors: [mathlib/module/Mathlib.Order.Hom.PowersetCard]
   utility: none
   digest: Increasing triples count swap cuts for decreasing-pattern avoidance and containment. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Overlap cut counts for Archer's circular 1432 problem (#47909)

The two counts match the overlap terms in
`ArcherCountingArithmetic.length_at_most_two` and `ArcherCountingArithmetic.k_four`.
The transfer theorems take the overlap parametrization and the respective
decreasing-pattern classification as explicit hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432.OverlapCutCounts

/-- The three entries of the embedding are the positive cuts minus one. -/
abbrev CutTriple (n : ℕ) := Fin 3 ↪o Fin n

/-- Read a cut in the positive indexing used by the block swap. -/
def cut {n : ℕ} (t : CutTriple n) (i : Fin 3) : ℕ :=
  (t i).val + 1

/-- The cut condition for avoiding a decreasing triple. -/
def SurvivesThree {n : ℕ} (t : CutTriple n) : Prop :=
  cut t 2 = n ∧ cut t 1 = cut t 0 + 1

/-- The final cut is strictly below the size. -/
def EndsBelow {n : ℕ} (t : CutTriple n) : Prop :=
  cut t 2 < n

def HasGap {n : ℕ} (t : CutTriple n) : Prop :=
  cut t 0 + 1 < cut t 1 ∨ cut t 1 + 1 < cut t 2

/-- The cut condition for containing a decreasing quadruple. -/
def ContainsFour {n : ℕ} (t : CutTriple n) : Prop :=
  EndsBelow t ∧ HasGap t

/-- Both gaps between neighboring cuts have length one. -/
def Consecutive {n : ℕ} (t : CutTriple n) : Prop :=
  cut t 1 = cut t 0 + 1 ∧ cut t 2 = cut t 1 + 1

private def tripleOf {n : ℕ} (a b c : ℕ)
    (hab : a < b) (hbc : b < c) (hc : c < n) : CutTriple n :=
  let entries : Fin 3 → Fin n :=
    ![⟨a, hab.trans (hbc.trans hc)⟩, ⟨b, hbc.trans hc⟩, ⟨c, hc⟩]
  OrderEmbedding.ofStrictMono entries (Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · change a < b
      exact hab
    · change b < c
      exact hbc))

private theorem cut_lt {n : ℕ} (t : CutTriple n) {i j : Fin 3} (hij : i < j) :
    cut t i < cut t j :=
  Nat.add_lt_add_right (Fin.lt_def.mp (t.strictMono hij)) 1

private def endingTriple {n : ℕ} (i : Fin (n - 2)) : CutTriple n :=
  have hi := i.isLt
  tripleOf i.val (i.val + 1) (n - 1) (by omega) (by omega) (by omega)

/-- Choose the first zero-based cut. The other cuts are one step later and at the end. -/
def survivesThreeEquiv (n : ℕ) : {t : CutTriple n // SurvivesThree t} ≃ Fin (n - 2) where
  toFun t := ⟨(t.val 0).val, by
    obtain ⟨hc, hb⟩ := t.property
    have hbc := cut_lt t.val (by decide : (1 : Fin 3) < 2)
    unfold cut at hc hb hbc
    omega⟩
  invFun i := ⟨endingTriple (n := n) i, by
    have hi := i.isLt
    refine ⟨?_, rfl⟩
    change n - 1 + 1 = n
    omega⟩
  left_inv t := by
    obtain ⟨hc, hb⟩ := t.property
    unfold cut at hc hb
    apply Subtype.ext
    apply RelEmbedding.ext
    intro j
    apply Fin.ext
    fin_cases j
    · rfl
    · change (t.val 0).val + 1 = (t.val 1).val
      omega
    · change n - 1 = (t.val 2).val
      omega
  right_inv i := by
    apply Fin.ext
    rfl

/-- For cuts ending below the size, restrict the same embedding to the smaller codomain. -/
def endsBelowEquiv (n : ℕ) : {t : CutTriple n // EndsBelow t} ≃ CutTriple (n - 1) where
  toFun t :=
    OrderEmbedding.ofStrictMono
      (fun j => ⟨(t.val j).val, by
        have hj := j.isLt
        have hj₂ : j ≤ (2 : Fin 3) := Fin.le_def.mpr (by
          change j.val ≤ 2
          omega)
        have hle := Fin.le_def.mp (t.val.monotone hj₂)
        have ht : (t.val 2).val + 1 < n := t.property
        omega⟩)
      (fun _ _ hij => Fin.lt_def.mpr (Fin.lt_def.mp (t.val.strictMono hij)))
  invFun t := ⟨t.comp (Fin.castLEOrderEmb (Nat.sub_le n 1)), by
    have hc := (t 2).isLt
    change (t 2).val + 1 < n
    omega⟩
  left_inv t := by
    apply Subtype.ext
    apply RelEmbedding.ext
    intro j
    apply Fin.ext
    rfl
  right_inv t := by
    apply RelEmbedding.ext
    intro j
    apply Fin.ext
    rfl

private theorem not_consecutive_iff_hasGap {n : ℕ} (t : CutTriple n) :
    ¬ Consecutive t ↔ HasGap t := by
  have hab := cut_lt t (by decide : (0 : Fin 3) < 1)
  have hbc := cut_lt t (by decide : (1 : Fin 3) < 2)
  unfold Consecutive HasGap
  omega

/-- Quadruple cuts are the complement of the consecutive triples in the smaller codomain. -/
def containsFourEquiv (n : ℕ) :
    {t : CutTriple n // ContainsFour t} ≃
      {t : CutTriple (n - 1) // ¬ Consecutive t} := by
  change {t : CutTriple n // EndsBelow t ∧ HasGap t} ≃ _
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (EndsBelow (n := n)) HasGap).symm.trans ?_
  refine (endsBelowEquiv n).subtypeEquiv ?_
  intro t
  have hval (j : Fin 3) : ((endsBelowEquiv n t) j).val = (t.val j).val := rfl
  have hgap : HasGap t.val ↔ HasGap (endsBelowEquiv n t) := by
    unfold HasGap
    simp only [cut, hval]
  rw [hgap]
  exact (not_consecutive_iff_hasGap (endsBelowEquiv n t)).symm

private def consecutiveTriple {n : ℕ} (i : Fin (n - 3)) : CutTriple (n - 1) :=
  have hi := i.isLt
  tripleOf i.val (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega)

/-- Choose the first zero-based cut of a consecutive triple below the size. -/
def consecutiveBelowEquiv (n : ℕ) :
    {t : CutTriple (n - 1) // Consecutive t} ≃ Fin (n - 3) where
  toFun t := ⟨(t.val 0).val, by
    obtain ⟨hb, hc⟩ := t.property
    have hbound := (t.val 2).isLt
    unfold cut at hb hc
    omega⟩
  invFun i := ⟨consecutiveTriple (n := n) i, by
    constructor
    · rfl
    · change i.val + 2 + 1 = (i.val + 1 + 1) + 1
      omega⟩
  left_inv t := by
    obtain ⟨hb, hc⟩ := t.property
    unfold cut at hb hc
    apply Subtype.ext
    apply RelEmbedding.ext
    intro j
    apply Fin.ext
    fin_cases j
    · rfl
    · change (t.val 0).val + 1 = (t.val 1).val
      omega
    · change (t.val 0).val + 2 = (t.val 2).val
      omega
  right_inv i := by
    apply Fin.ext
    rfl

/-- Number of cuts satisfying the decreasing-triple avoidance condition. -/
theorem card_survivesThree (n : ℕ) :
    Nat.card {t : CutTriple n // SurvivesThree t} = n - 2 :=
  Nat.card_eq_of_equiv_fin (survivesThreeEquiv n)

/-- Number of cuts satisfying the decreasing-quadruple containment condition. -/
theorem card_containsFour (n : ℕ) :
    Nat.card {t : CutTriple n // ContainsFour t} = (n - 1).choose 3 - (n - 3) := by
  classical
  have hall : Nat.card (CutTriple (n - 1)) = (n - 1).choose 3 := by
    rw [Nat.card_congr (Set.powersetCard.ofFinEmbEquiv (n := 3) (I := Fin (n - 1))),
      Set.powersetCard.card, Nat.card_fin]
  have hsplit :
      Nat.card {t : CutTriple (n - 1) // Consecutive t} +
        Nat.card {t : CutTriple (n - 1) // ¬ Consecutive t} =
        Nat.card (CutTriple (n - 1)) := by
    simpa only [Nat.card_sum] using
      Nat.card_congr (Equiv.sumCompl (Consecutive (n := n - 1)))
  rw [Nat.card_eq_of_equiv_fin (consecutiveBelowEquiv n), hall] at hsplit
  rw [Nat.card_congr (containsFourEquiv n)]
  omega

/-!
To use either transfer, supply the equivalence `cuts` to the nonidentity rooted
overlap and the corresponding classification of `successorOfWord`. The predicate
`p` is avoidance of a decreasing triple for the first transfer and containment
of a decreasing quadruple for the second.
-/

theorem transfer_survivesThree {n : ℕ} {α : Type*} (cuts : CutTriple n ≃ α)
    (p : α → Prop) (h : ∀ t, SurvivesThree t ↔ p (cuts t)) :
    Nat.card {x : α // p x} = n - 2 := by
  calc
    _ = Nat.card {t : CutTriple n // SurvivesThree t} :=
      Nat.card_congr (cuts.subtypeEquiv h).symm
    _ = n - 2 := card_survivesThree n

theorem transfer_containsFour {n : ℕ} {α : Type*} (cuts : CutTriple n ≃ α)
    (p : α → Prop) (h : ∀ t, ContainsFour t ↔ p (cuts t)) :
    Nat.card {x : α // p x} = (n - 1).choose 3 - (n - 3) := by
  calc
    _ = Nat.card {t : CutTriple n // ContainsFour t} :=
      Nat.card_congr (cuts.subtypeEquiv h).symm
    _ = (n - 1).choose 3 - (n - 3) := card_containsFour n

end ArcherCircular1432.OverlapCutCounts
