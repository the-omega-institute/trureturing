/- GID: D5/S3/Combinatorics/Poset/UMEL/Shellability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/UMEL/Shellability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cover labels and lower Whitney matrices of bounded graded posets. -/

import Mathlib.Order.Grade
import Mathlib.Order.SuccPred.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex

/-! Cover labels and lower Whitney matrices of bounded graded posets. -/

namespace CoronFerroniLi

/-- A labeling of the actual covers of a poset. -/
def CoverLabel (V : Type u) [PartialOrder V] (Λ : Type v) :=
  {e : V × V // e.1 ⋖ e.2} → Λ

section SourceModel

variable {V : Type u} [PartialOrder V]
variable {Λ : Type v} [LinearOrder Λ]

/-- The list records the successive vertices after `x`, including the endpoint `y`. -/
def Saturated (x y : V) : List V → Prop
  | [] => x = y
  | z :: zs => x ⋖ z ∧ Saturated z y zs

/-- Every comparison is weak, including the comparisons at ties. -/
def rising : List Λ → Prop
  | x :: y :: ys => x ≤ y ∧ rising (y :: ys)
  | _ => True

instance (w : List Λ) : Decidable (rising w) := by
  induction w with
  | nil => exact isTrue trivial
  | cons a w ih =>
    cases w with
    | nil => exact isTrue trivial
    | cons b w =>
      change Decidable (a ≤ b ∧ rising (b :: w))
      exact @instDecidableAnd _ _ (inferInstanceAs (Decidable (a ≤ b))) ih

/-- Weak lexicographic comparison, with the usual prefix rule. -/
def lexLE : List Λ → List Λ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLE as bs)

instance (w z : List Λ) : Decidable (lexLE w z) := by
  induction w generalizing z with
  | nil => exact isTrue trivial
  | cons a w ih =>
    cases z with
    | nil => exact isFalse id
    | cons b z =>
      change Decidable (a < b ∨ a = b ∧ lexLE w z)
      letI := ih z
      infer_instance

/-- The edge word uses only the label of each actual cover. -/
def coverWord (label : CoverLabel V Λ) {x y : V} {c : List V} (h : Saturated x y c) : List Λ :=
  match c with
  | [] => []
  | z :: zs => label ⟨(x, z), h.1⟩ :: coverWord label (c := zs) h.2

/-- The published EL condition on a function defined exactly on covers. -/
def CoverEL (label : CoverLabel V Λ) : Prop :=
  ∀ x y : V, x ≤ y → ∃ c, ∃ hc : Saturated x y c,
    rising (coverWord label hc) ∧
      ∀ d (hd : Saturated x y d), (rising (coverWord label hd) → d = c) ∧
        lexLE (coverWord label hc) (coverWord label hd)

def ELShellable (V : Type u) [PartialOrder V] : Prop :=
  ∃ (Λ : Type v) (order : LinearOrder Λ) (label : CoverLabel V Λ), @CoverEL V _ Λ order label

variable [Fintype V]

noncomputable def covers (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => x ⋖ y

private theorem mem_covers {x y : V} : y ∈ covers x ↔ x ⋖ y := by
  classical
  simp [covers]

noncomputable def coverOutgoing (label : CoverLabel V Λ) (x : V) : Finset Λ := by
  classical
  exact (covers x).attach.image fun y => label ⟨(x,y.val), mem_covers.mp y.property⟩

noncomputable def coverIndex (label : CoverLabel V Λ) {x y : V} (h : x ⋖ y) : ℕ :=
  ((coverOutgoing label x).filter (· < label ⟨(x,y),h⟩)).card + 1

noncomputable def coverDescents (label : CoverLabel V Λ) {x y : V} (h : x ⋖ y) : ℕ :=
  ((coverOutgoing label y).filter (· < label ⟨(x,y),h⟩)).card

noncomputable def coverWidth (label : CoverLabel V Λ) (x : V) (i : ℕ) : ℕ :=
  ((covers x).attach.filter fun y => coverIndex label (mem_covers.mp y.property) = i).card

variable [GradeOrder ℕ V]

/-- CFL Definitions 3.1, 3.2 and 3.7 on actual cover labels. -/
structure CoverUMEL (label : CoverLabel V Λ) : Prop where
  el : CoverEL label
  uniformWidth : ∀ x x' : V, grade ℕ x = grade ℕ x' → ∀ i : ℕ,
    coverWidth label x i = coverWidth label x' i
  uniformDescent : ∀ {x y x' y' : V} (h : x ⋖ y) (h' : x' ⋖ y'),
    grade ℕ x = grade ℕ x' → coverIndex label h = coverIndex label h' →
    coverDescents label h = coverDescents label h'
  monotoneDescent : ∀ {x y x' y' : V} (h : x ⋖ y) (h' : x' ⋖ y'),
    grade ℕ x = grade ℕ x' → coverIndex label h ≤ coverIndex label h' →
    coverDescents label h ≤ coverDescents label h'

def UMELShellable (V : Type u) [PartialOrder V] [Fintype V] [GradeOrder ℕ V] : Prop :=
  ∃ (Λ : Type v) (order : LinearOrder Λ) (label : CoverLabel V Λ), @CoverUMEL V _ Λ order _ _ label

noncomputable def lowerCount (r : V → ℕ) (x : V) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => y ≤ x ∧ r y = j).card

def LowerUniform (r : V → ℕ) : Prop :=
  ∀ x y, r x = r y → ∀ j ≤ r x, lowerCount r x j = lowerCount r y j

def AllMinors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (i j : Fin k → Fin n), StrictMono i → StrictMono j →
    0 ≤ (A.submatrix i j).det

/-- A matrix representing the Whitney numbers, including the forced zeros above the diagonal. -/
def IsWhitney {n : ℕ} (r : V → ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) : Prop :=
  ∀ x (i j : Fin (n+1)), r x = i → A i j = lowerCount r x j

def TN [OrderTop V] (r : V → ℕ) : Prop :=
  LowerUniform r ∧ ∃ A : Matrix (Fin (r ⊤ + 1)) (Fin (r ⊤ + 1)) ℤ,
    IsWhitney r A ∧ AllMinors A

end SourceModel

/-- The numerical rank of the dual is the height of the original poset minus its rank. -/
def dualRank (V : Type u) [PartialOrder V] [BoundedOrder V] [GradeOrder ℕ V] (x : Vᵒᵈ) : ℕ :=
  grade ℕ (⊤ : V) - grade ℕ (OrderDual.ofDual x)

@[reducible] def dualGradeMin (V : Type u) [PartialOrder V] [BoundedOrder V] [GradeOrder ℕ V] :
    GradeMinOrder ℕ Vᵒᵈ where
  grade := dualRank V
  grade_strictMono := by
    intro x y hxy
    have h : OrderDual.ofDual y < OrderDual.ofDual x := hxy
    have h1 := (grade_strictMono (𝕆 := ℕ)).monotone (a := OrderDual.ofDual x) le_top
    have h2 := (grade_strictMono (𝕆 := ℕ)) h
    unfold dualRank
    omega
  covBy_grade := by
    intro x y hxy
    have h : OrderDual.ofDual y ⋖ OrderDual.ofDual x := ofDual_covBy_ofDual_iff.mpr hxy
    have h1 := (grade_strictMono (𝕆 := ℕ)).monotone (a := OrderDual.ofDual x) le_top
    have h2 := Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)
    apply Nat.covBy_iff_add_one_eq.mpr
    unfold dualRank
    omega
  isMin_grade := by
    intro x hx
    have h : x = (⊥ : Vᵒᵈ) := isMin_iff_eq_bot.mp hx
    subst x
    change IsMin (grade ℕ (⊤ : V) - grade ℕ (⊤ : V))
    rw [Nat.sub_self]
    exact isMin_bot

end CoronFerroniLi

namespace CFL.Poset

open Quiver
open scoped BigOperators

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ]

scoped instance covers : Quiver P := ⟨fun x y => PLift (x ⋖ y)⟩

scoped instance (x y : P) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (PLift (x ⋖ y)))

noncomputable scoped instance (x y : P) : Fintype (x ⟶ y) := by
  classical
  change Fintype (PLift (x ⋖ y))
  infer_instance

abbrev EdgeLabel (P Λ : Type*) [PartialOrder P] :=
  ∀ {x y : P}, (x ⟶ y) → Λ

def labels (label : EdgeLabel P Λ) {x : P} :
    ∀ {y : P}, Path x y → List Λ
  | _, .nil => []
  | _, .cons p e => (labels label p).concat (label e)

def Rising (label : EdgeLabel P Λ) {x y : P} (p : Path x y) : Prop :=
  (labels label p).Pairwise (· ≤ ·)

/-- CFL Definition 2.1. -/
def IsEL (label : EdgeLabel P Λ) : Prop :=
  ∀ x y : P, x ≤ y →
    ∃ p : Path x y, Rising label p ∧
      (∀ q : Path x y, Rising label q → q = p) ∧
      (∀ q : Path x y, ¬ List.Lex (· < ·) (labels label q) (labels label p))

section Adjacent

open Quiver

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ]

private theorem rising_iff_adjacent (label : EdgeLabel P Λ) {a b : P} (p : Path a b) :
    Rising label p ↔ (labels label p).IsChain (· ≤ ·) := by
  exact List.isChain_iff_pairwise.symm

end Adjacent

end CFL.Poset

namespace CoronFerroniLi

section ListConventions

variable {Λ : Type v} [LinearOrder Λ]

private theorem rising_iff_isChain (w : List Λ) : rising w ↔ w.IsChain (· ≤ ·) := by
  induction w with
  | nil => simp [rising]
  | cons a w ih =>
    cases w with
    | nil => simp [rising]
    | cons b w => rw [List.isChain_cons_cons, rising, ih]

private theorem lexLE_iff (w z : List Λ) : lexLE w z ↔ w = z ∨ List.Lex (· < ·) w z := by
  induction w generalizing z with
  | nil => cases z <;> simp [lexLE]
  | cons a w ih =>
    cases z with
    | nil => simp [lexLE]
    | cons b z =>
      rw [lexLE, List.cons.injEq, List.cons_lex_cons_iff, ih]
      tauto

end ListConventions

end CoronFerroniLi

namespace CFL.CoverBridge

open scoped CFL.Poset

section ChainBridge

open Quiver

variable {P : Type u} [PartialOrder P] {Λ : Type v}

abbrev edgeLabel (f : CoronFerroniLi.CoverLabel P Λ) : CFL.Poset.EdgeLabel P Λ :=
  fun {x y} e => f ⟨(x,y),e.down⟩

private def suffix {x : P} : {y : P} → Path x y → List P
  | _, .nil => []
  | y, .cons p _ => (suffix p).concat y

private theorem saturated_concat {x y z : P} {c : List P} (hc : CoronFerroniLi.Saturated x y c)
    (hyz : y ⋖ z) : CoronFerroniLi.Saturated x z (c.concat z) := by
  induction c generalizing x with
  | nil =>
    change x = y at hc
    subst x
    exact ⟨hyz,rfl⟩
  | cons a c ih => exact ⟨hc.1, ih hc.2⟩

private theorem suffix_saturated {x y : P} (p : Path x y) :
    CoronFerroniLi.Saturated x y (suffix p) := by
  induction p with
  | nil => rfl
  | cons p e ih => exact saturated_concat ih e.down

private def pathOf {x y : P} {c : List P} (hc : CoronFerroniLi.Saturated x y c) : Path x y :=
  match c with
  | [] => hc ▸ Path.nil
  | z :: zs => (Hom.toPath (V := P) (PLift.up hc.1 : x ⟶ z)).comp (pathOf (c := zs) hc.2)

private theorem pathOf_concat {x y z : P} {c : List P} (hc : CoronFerroniLi.Saturated x y c)
    (hyz : y ⋖ z) : pathOf (saturated_concat hc hyz) = (pathOf hc).cons ⟨hyz⟩ := by
  induction c generalizing x with
  | nil =>
    change x = y at hc
    subst x
    rfl
  | cons a c ih =>
    change (Hom.toPath (V := P) (PLift.up hc.1 : x ⟶ a)).comp (pathOf (saturated_concat hc.2 hyz)) = _
    rw [ih hc.2]
    rfl

private theorem pathOf_suffix {x y : P} (p : Path x y) : pathOf (suffix_saturated p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    cases e with
    | up h =>
      change pathOf (saturated_concat (suffix_saturated p) h) = _
      exact (pathOf_concat (suffix_saturated p) h).trans (congrArg (fun q => q.cons ⟨h⟩) ih)

private theorem suffix_comp {x y z : P} (p : Path x y) (q : Path y z) :
    suffix (p.comp q) = suffix p ++ suffix q := by
  induction q with
  | nil => simp [suffix]
  | cons q e ih => simp [suffix, ih, List.concat_eq_append, List.append_assoc]

private theorem suffix_pathOf {x y : P} {c : List P} (hc : CoronFerroniLi.Saturated x y c) :
    suffix (pathOf hc) = c := by
  induction c generalizing x with
  | nil =>
    change x = y at hc
    subst x
    rfl
  | cons a c ih =>
    change suffix ((Hom.toPath (V := P) (PLift.up hc.1 : x ⟶ a)).comp (pathOf hc.2)) = _
    rw [suffix_comp, ih hc.2]
    rfl

private theorem coverWord_concat (f : CoronFerroniLi.CoverLabel P Λ) {x y z : P} {c : List P}
    (hc : CoronFerroniLi.Saturated x y c) (hyz : y ⋖ z) :
    CoronFerroniLi.coverWord f (saturated_concat hc hyz) =
      (CoronFerroniLi.coverWord f hc).concat (f ⟨(y,z),hyz⟩) := by
  induction c generalizing x with
  | nil =>
    change x = y at hc
    subst x
    rfl
  | cons a c ih =>
    change f ⟨(x,a),hc.1⟩ :: CoronFerroniLi.coverWord f (saturated_concat hc.2 hyz) = _
    rw [ih hc.2]
    rfl

private theorem words_eq (f : CoronFerroniLi.CoverLabel P Λ) {x y : P} (p : Path x y) :
    CoronFerroniLi.coverWord f (suffix_saturated p) = CFL.Poset.labels (edgeLabel f) p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change CoronFerroniLi.coverWord f (saturated_concat (suffix_saturated p) e.down) = _
    exact (coverWord_concat f (suffix_saturated p) e.down).trans
      (congrArg (fun w => w.concat (edgeLabel f e)) ih)

private theorem coverWord_congr (f : CoronFerroniLi.CoverLabel P Λ) {x y : P} {c d : List P}
    (hc : CoronFerroniLi.Saturated x y c) (hd : CoronFerroniLi.Saturated x y d)
    (h : c = d) : CoronFerroniLi.coverWord f hc = CoronFerroniLi.coverWord f hd := by
  subst d
  rfl

private theorem suffix_injective {x y : P} : Function.Injective (suffix (x := x) (y := y)) := by
  intro p q heq
  have k {c d : List P} (hc : CoronFerroniLi.Saturated x y c) (hd : CoronFerroniLi.Saturated x y d)
      (h : c = d) : pathOf hc = pathOf hd := by
    subst d
    rfl
  exact (pathOf_suffix p).symm.trans ((k (suffix_saturated p) (suffix_saturated q) heq).trans (pathOf_suffix q))

variable [LinearOrder Λ]

private theorem lex_iff (a b : List Λ) : CoronFerroniLi.lexLE a b ↔ ¬ List.Lex (· < ·) b a := by
  rw [CoronFerroniLi.lexLE_iff]
  change a = b ∨ a < b ↔ ¬ b < a
  exact or_comm.trans (le_iff_lt_or_eq.symm.trans not_lt.symm)

private theorem rising_iff (f : CoronFerroniLi.CoverLabel P Λ) {x y : P} (p : Path x y) :
    CoronFerroniLi.rising (CoronFerroniLi.coverWord f (suffix_saturated p)) ↔
      CFL.Poset.Rising (edgeLabel f) p := by
  rw [words_eq, CoronFerroniLi.rising_iff_isChain, CFL.Poset.rising_iff_adjacent]

theorem coverEL_to_pathEL (f : CoronFerroniLi.CoverLabel P Λ) :
    CoronFerroniLi.CoverEL f → CFL.Poset.IsEL (edgeLabel f) := by
  intro h x y hxy
  obtain ⟨c, hc, hr, hall⟩ := h x y hxy
  let p := pathOf hc
  have hp : suffix p = c := suffix_pathOf hc
  have hw := coverWord_congr f (suffix_saturated p) hc hp
  refine ⟨p, (rising_iff f p).mp (hw.symm ▸ hr), ?_, ?_⟩
  · intro q hq
    exact suffix_injective
      (((hall (suffix q) (suffix_saturated q)).1 ((rising_iff f q).mpr hq)).trans hp.symm)
  · intro q
    have hlex := (hall (suffix q) (suffix_saturated q)).2
    rw [← hw, lex_iff, words_eq, words_eq] at hlex
    exact hlex

end ChainBridge

end CFL.CoverBridge
