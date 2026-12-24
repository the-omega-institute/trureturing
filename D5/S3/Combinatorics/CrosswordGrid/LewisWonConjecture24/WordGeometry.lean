/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/WordGeometry
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Order special words and account for the capacities of each line. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Prod.Lex.Basic
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackColumn

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

open private sameAcross_single_black_iff from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackGeometry

open private mem_transposeGrid transpose_ordinaryRow from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackColumn

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
variable {n : ℕ} {W : Finset (Cell n)}

def acrossLine (w : AcrossWords W) : Fin n :=
  Quotient.lift (fun c : AcrossCells W => c.val.1) (fun a b h => (show SameAcross W a.val b.val from h).1) w

@[simp] private theorem acrossLine_mk (c : AcrossCells W) :
    acrossLine (Quotient.mk (acrossWordSetoid W) c) = c.val.1 := rfl

private theorem acrossLine_special (w : AcrossWords W) : ¬ OrdinaryRow W (acrossLine w) :=
  Quotient.inductionOn w fun c => c.property.2

/-- Column coordinates in the exact quotient word. -/
noncomputable def acrossWordCols (w : AcrossWords W) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ c : AcrossCells W,
    Quotient.mk (acrossWordSetoid W) c = w ∧ c.val.2 = j

private theorem mem_acrossWordCols_iff (w : AcrossWords W) (j : Fin n) :
    j ∈ acrossWordCols w ↔ ∃ h : (acrossLine w, j) ∈ W,
      Quotient.mk (acrossWordSetoid W) ⟨(acrossLine w, j), h, acrossLine_special w⟩ = w := by
  classical
  simp only [acrossWordCols, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c.property.1, rfl⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨_, h, acrossLine_special w⟩, hw, rfl⟩

private theorem acrossWordCols_disjoint {w v : AcrossWords W}
    (hline : acrossLine w = acrossLine v) (hne : w ≠ v) :
    Disjoint (acrossWordCols w) (acrossWordCols v) := by
  refine Finset.disjoint_left.mpr fun j hw hv => hne ?_
  obtain ⟨hww, hw⟩ := (mem_acrossWordCols_iff w j).mp hw
  obtain ⟨hvv, hv⟩ := (mem_acrossWordCols_iff v j).mp hv
  have eq : (⟨(acrossLine w, j), hww, acrossLine_special w⟩ : AcrossCells W) =
      ⟨(acrossLine v, j), hvv, acrossLine_special v⟩ :=
    Subtype.ext (Prod.ext hline rfl)
  exact hw.symm.trans ((congrArg (Quotient.mk (acrossWordSetoid W)) eq).trans hv)

noncomputable def acrossOrdinary (w : AcrossWords W) : Finset (Fin n) :=
  acrossWordCols w ∩ ordinaryCols W

noncomputable def acrossLineWords (W : Finset (Cell n)) (i : Fin n) :
    Finset (AcrossWords W) :=
  Finset.univ.filter fun w => acrossLine w = i

@[simp] private theorem mem_acrossLineWords {i : Fin n} {w : AcrossWords W} :
    w ∈ acrossLineWords W i ↔ acrossLine w = i := by
  simp [acrossLineWords]

@[simp] private theorem transpose_sameAcross (W : Finset (Cell n)) (c d : Cell n) :
    SameAcross (transposeGrid W) c.swap d.swap ↔ SameDown W c d := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨u, v⟩
  simp [SameAcross, SameDown]

@[simp] private theorem transpose_sameDown (W : Finset (Cell n)) (c d : Cell n) :
    SameDown (transposeGrid W) c.swap d.swap ↔ SameAcross W c d := by
  simpa using (transpose_sameAcross (transposeGrid W) c.swap d.swap).symm

def downWordTranspose (W : Finset (Cell n)) :
    DownWords W ≃ AcrossWords (transposeGrid W) := by
  let cell : DownCells W ≃ AcrossCells (transposeGrid W) :=
    { toFun := fun c => ⟨c.val.swap, by
        rcases c with ⟨⟨i, j⟩, hw, hs⟩
        exact ⟨mem_transposeGrid.mpr hw, fun ho => hs ((transpose_ordinaryRow W j).mp ho)⟩⟩
      invFun := fun c => ⟨c.val.swap, by
        rcases c with ⟨⟨i, j⟩, hw, hs⟩
        exact ⟨mem_transposeGrid.mp hw, fun ho => hs ((transpose_ordinaryRow W i).mpr ho)⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact Quotient.congr cell (fun {a b} => by
    change SameDown W a.val b.val ↔ SameAcross (transposeGrid W) a.val.swap b.val.swap
    exact (transpose_sameAcross W _ _).symm)

/-- Index single-interior-black rows by increasing black column, breaking ties by row. -/
noncomputable def singleRows (W : Finset (Cell n)) : Finset (Fin n ×ₗ Fin n) := by
  classical
  exact Finset.univ.filter fun q => SingleInteriorBlackRow W (ofLex q).2 (ofLex q).1

noncomputable def singleRowAt (W : Finset (Cell n)) (i : Fin (singleRows W).card) :
    Fin n × Fin n :=
  ofLex ((singleRows W).orderEmbOfFin rfl i)

private theorem singleRowAt_spec (i : Fin (singleRows W).card) :
    SingleInteriorBlackRow W (singleRowAt W i).2 (singleRowAt W i).1 := by
  classical
  have hm := Finset.orderEmbOfFin_mem (singleRows W) rfl i
  unfold singleRows at hm
  exact (Finset.mem_filter.mp hm).2

private theorem singleRowAt_col_mono (W : Finset (Cell n)) :
    Monotone (fun i => (singleRowAt W i).1) := by
  intro i j hij
  have hs := ((singleRows W).orderEmbOfFin rfl).monotone hij
  rcases Prod.Lex.le_iff.mp hs with h | h
  · exact h.le
  · exact h.1.le

private theorem singleRowAt_row_injective (W : Finset (Cell n)) :
    Function.Injective (fun i => (singleRowAt W i).2) := by
  intro i j he
  change (singleRowAt W i).2 = (singleRowAt W j).2 at he
  have hi := singleRowAt_spec (W := W) i
  have hj := singleRowAt_spec (W := W) j
  have hblack : (singleRowAt W i).1 = (singleRowAt W j).1 := by
    by_contra h
    have hw := (hj.1 (singleRowAt W i).1).mpr h
    rw [← he] at hw
    exact (hi.1 _).mp hw rfl
  exact ((singleRows W).orderEmbOfFin rfl).injective
    (Prod.ext hblack he)

noncomputable def singleRep (W : Finset (Cell n)) (right : Bool)
    (i : Fin (singleRows W).card) : AcrossCells W := by
  let j := (singleRowAt W i).1
  let r := (singleRowAt W i).2
  have h := singleRowAt_spec (W := W) i
  let col : Fin n := if right then ⟨j.val + 1, h.2.2⟩ else ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hcol : col ≠ j := by
    have hj : 0 < j.val := h.2.1
    cases right
    · exact fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
    · exact fun he => (Nat.ne_of_gt (Nat.lt_succ_self j.val)) (congrArg Fin.val he)
  exact ⟨(r, col), (h.1 col).mpr hcol, fun ho => (h.1 j).mp (ho j) rfl⟩

private theorem singleRep_left_lt (i : Fin (singleRows W).card) :
    (singleRep W false i).val.2 < (singleRowAt W i).1 :=
  (singleRowAt_spec i).2.1

private theorem singleRep_right_lt (i : Fin (singleRows W).card) :
    (singleRowAt W i).1 < (singleRep W true i).val.2 := by
  change (singleRowAt W i).1.val < (singleRowAt W i).1.val + 1
  omega

noncomputable def singleWord (W : Finset (Cell n)) (right : Bool) :
    Fin (singleRows W).card ↪ AcrossWords W :=
  ⟨fun i => Quotient.mk _ (singleRep W right i),
    fun _ _ h => singleRowAt_row_injective W (congrArg acrossLine h)⟩

private theorem singleWord_disjoint (W : Finset (Cell n)) :
    Disjoint (Set.range (singleWord W false)) (Set.range (singleWord W true)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i, rfl⟩ ⟨j, he⟩
  have hi : j = i := singleRowAt_row_injective W (congrArg acrossLine he)
  subst j
  have hs := (sameAcross_single_black_iff (singleRowAt_spec (W := W) i)).mp (Quotient.exact he)
  exact hs.elim (fun h => (h.1.trans (singleRep_right_lt i)).false)
    (fun h => (h.2.trans (singleRep_left_lt i)).false)

private theorem singleWord_ordinary (i : Fin (singleRows W).card) (right : Bool) :
    acrossOrdinary (singleWord W right i) =
      if right then rightOrdinaryCols W (singleRowAt W i).1
      else leftOrdinaryCols W (singleRowAt W i).1 := by
  classical
  ext j
  have h := singleRowAt_spec (W := W) i
  have side : j ∈ acrossWordCols (singleWord W right i) ↔
      SameAcross W ((singleRowAt W i).2, j) (singleRep W right i).val := by
    rw [mem_acrossWordCols_iff]
    constructor
    · rintro ⟨_, he⟩
      exact Quotient.exact he
    · intro hs
      refine ⟨hs.2 j (min_le_left _ _) (le_max_left _ _), Quotient.sound hs⟩
  rw [acrossOrdinary, Finset.mem_inter, side]
  cases right
  · simp only [Bool.false_eq_true, ite_false, leftOrdinaryCols, Finset.mem_filter]
    change (SameAcross W ((singleRowAt W i).2, j)
      ((singleRowAt W i).2, (singleRep W false i).val.2) ∧ _) ↔ _
    rw [sameAcross_single_black_iff h]
    have hl := singleRep_left_lt (W := W) i
    grind
  · simp only [ite_true, rightOrdinaryCols, Finset.mem_filter]
    change (SameAcross W ((singleRowAt W i).2, j)
      ((singleRowAt W i).2, (singleRep W true i).val.2) ∧ _) ↔ _
    rw [sameAcross_single_black_iff h]
    have hr := singleRep_right_lt (W := W) i
    grind

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
