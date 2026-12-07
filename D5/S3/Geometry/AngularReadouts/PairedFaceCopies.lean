/- GID: D5/S3/Geometry/AngularReadouts/PairedFaceCopies
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairedFaceCopies
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cross-gluing two sorted face pairs enforces four equal exposed bits; a chain realizes every even positive arity with a unique internal assignment. -/
import D5.S3.Geometry.AngularReadouts.TetrahedralThreeLiteral

namespace D5.S3.Geometry.AngularReadouts.PairedFaceCopies
open TetrahedralThreeLiteral TetrahedralPrefixWindow

set_option autoImplicit false

/-- High and low outputs of the two cells are paired in opposite order. -/
def crossed (a b c d hi lo : Bool) : Prop :=
  cell a b hi lo ∧ cell c d lo hi

theorem crossed_iff (a b c d hi lo : Bool) :
    crossed a b c d hi lo ↔ b = a ∧ c = a ∧ d = a ∧ hi = a ∧ lo = a := by
  simp only [crossed, cell, face_order_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> cases hi <;> cases lo <;> decide

abbrev Taps (k : ℕ) := Fin k → Bool × Bool
abbrev Private (k : ℕ) := Fin k → Bool × Bool × Bool

/-- The two chain ends and two tap faces per link are exposed. The empty chain is a wire.
    At each link the triple stores the outgoing value and the two crossed private faces. -/
def chain : (k : ℕ) → Bool → Bool → Taps k → Private k → Prop
  | 0, first, last, _, _ => last = first
  | k+1, first, last, taps, u =>
      crossed first (taps 0).1 (taps 0).2 (u 0).1 (u 0).2.1 (u 0).2.2 ∧
        chain k (u 0).1 last (fun j => taps j.succ) (fun j => u j.succ)

theorem chain_iff (k : ℕ) (first last : Bool) (taps : Taps k) (u : Private k) :
    chain k first last taps u ↔
      last = first ∧ (∀ j, taps j = (first,first)) ∧ (∀ j, u j = (first,first,first)) := by
  induction k generalizing first last with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain, crossed_iff, ih]
    constructor
    · rintro ⟨⟨b,c,d,hi,lo⟩,endEq,tapEq,privEq⟩
      refine ⟨endEq.trans d, Fin.cases (Prod.ext b c) (fun j => ?_),
        Fin.cases (Prod.ext d (Prod.ext hi lo)) (fun j => ?_)⟩
      · simpa only [d] using tapEq j
      · simpa only [d] using privEq j
    · rintro ⟨endEq,tapEq,privEq⟩
      have t := tapEq 0
      have p := privEq 0
      simp only [t, p, true_and, and_true, endEq]
      exact ⟨fun j => tapEq j.succ, fun j => privEq j.succ⟩


/-- The inventory is a bijection: each indexed occurrence and each individual pinned
    port appears exactly once among the four faces of the source cells. -/
structure Layout (V C P : Type*) where
  extra : V → ℕ
  ports : (C × Fin 4) ≃ ((Σ v, Fin (extra v + 1)) ⊕ P)
  pin : P → Bool

variable {V C P : Type*} (L : Layout V C P)

abbrev OccValues := (v : V) → Fin (L.extra v + 1) → Bool

def sourceCells (a : OccValues L) : Prop := ∀ c : C,
  let port := fun i : Fin 4 => Sum.elim (fun j => a j.1 j.2) L.pin (L.ports (c,i))
  cell (port 0) (port 1) (port 2) (port 3)

def source (a : V → Bool) : Prop := sourceCells L (fun v _ => a v)

structure Copies where
  first : OccValues L
  second : OccValues L
  privateFaces : (v : V) → Private (L.extra v)

def paired (s : Copies L) : Prop :=
  sourceCells L s.first ∧ sourceCells L s.second ∧ ∀ v,
    chain (L.extra v) (s.first v 0) (s.second v 0)
      (fun j => (s.first v j.succ, s.second v j.succ)) (s.privateFaces v)

def duplicate (a : V → Bool) : Copies L :=
  ⟨fun v _ => a v, fun v _ => a v, fun v _ => (a v,a v,a v)⟩

def original (s : Copies L) (v : V) : Bool := s.first v 0

theorem paired_iff (s : Copies L) :
    paired L s ↔ source L (original L s) ∧ s = duplicate L (original L s) := by
  constructor
  · rintro ⟨cells, _, chains⟩
    let coeff (v : V) := (chain_iff _ _ _ _ _).1 (chains v)
    have hf : s.first = (duplicate L (original L s)).first := by
      funext v j
      exact Fin.cases rfl (fun i => congrArg Prod.fst ((coeff v).2.1 i)) j
    have hs : s.second = (duplicate L (original L s)).second := by
      funext v j
      exact Fin.cases (coeff v).1 (fun i => congrArg Prod.snd ((coeff v).2.1 i)) j
    have hp : s.privateFaces = (duplicate L (original L s)).privateFaces :=
      funext fun v => funext (coeff v).2.2
    have heq : s = duplicate L (original L s) := by
      cases s
      exact Copies.mk.injEq .. |>.mpr ⟨hf, hs, hp⟩
    rw [hf] at cells
    exact ⟨cells, heq⟩
  · rintro ⟨cells, heq⟩
    let a := original L s
    have hd : paired L (duplicate L a) :=
      ⟨cells, cells, fun _ => (chain_iff _ _ _ _ _).2 ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩
    exact heq.symm ▸ hd

/-- Every satisfying source assignment, with all its weights, has one paired lift. -/
def pairedEquiv : {s : Copies L // paired L s} ≃ {a : V → Bool // source L a} where
  toFun s := ⟨original L s.val, ((paired_iff L _).1 s.property).1⟩
  invFun a := ⟨duplicate L a.val, (paired_iff L _).2 ⟨a.property, rfl⟩⟩
  left_inv s := Subtype.ext ((paired_iff L _).1 s.property).2.symm
  right_inv _ := Subtype.ext rfl

end D5.S3.Geometry.AngularReadouts.PairedFaceCopies
