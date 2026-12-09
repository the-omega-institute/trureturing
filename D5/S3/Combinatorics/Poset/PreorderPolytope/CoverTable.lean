/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/CoverTable
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/CoverTable
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Normalize consecutive-rank cover tables under layer relabeling. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.Recoding
import Mathlib.Data.Finset.Basic

/-! Normalize consecutive-rank cover tables under layer relabeling. -/

namespace ClarkeDavisHigashitani

/-- The three nonempty predecessor sets of a Bool-labelled layer. -/
inductive Column where
  | zero | one | full
  deriving DecidableEq, Repr

namespace Column

def vertices : Column → Finset Bool
  | .zero => {false}
  | .one => {true}
  | .full => {false, true}

theorem vertices_nonempty (c : Column) : c.vertices.Nonempty := by
  cases c <;> decide

def swap : Bool → Column → Column
  | false, c => c
  | true, .zero => .one
  | true, .one => .zero
  | true, .full => .full

end Column

/-- One ordered pair of nonempty predecessor sets, indexed by the new Bool label. -/
abbrev Cover := Column × Column

namespace Cover

def column (c : Cover) (b : Bool) : Column := if b then c.2 else c.1

def relabel (c : Cover) (lower upper : Bool) : Cover :=
  if upper then (c.2.swap lower, c.1.swap lower)
  else (c.1.swap lower, c.2.swap lower)

@[simp] theorem relabel_id (c : Cover) : c.relabel false false = c := by
  cases c
  rfl

theorem relabel_relabel (c : Cover) (a b u v : Bool) :
    (c.relabel a b).relabel u v = c.relabel (a ^^ u) (b ^^ v) := by
  obtain ⟨l, r⟩ := c
  cases l <;> cases r <;> cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- The destination state determined by the incoming symmetry and the two columns. -/
def next (s : State) (c : Cover) : State :=
  if c.1 = c.2 ∨ s = .S ∧ (c = (.zero, .one) ∨ c = (.one, .zero))
  then .S else .A

end Cover

def Allowed (s : State) (b : Bool) : Prop := b = false ∨ s = .S

instance (s : State) (b : Bool) : Decidable (Allowed s b) := by
  unfold Allowed
  infer_instance

theorem allowed_xor {s : State} {a b : Bool} (ha : Allowed s a) (hb : Allowed s b) :
    Allowed s (a ^^ b) := by
  cases s <;> cases a <;> cases b <;> simp_all [Allowed]

theorem allowed_next_iff (s : State) (c : Cover) (upper : Bool) :
    Allowed (c.next s) upper ↔ ∃ lower, Allowed s lower ∧ c.relabel lower upper = c := by
  obtain ⟨l, r⟩ := c
  cases s <;> cases l <;> cases r <;> cases upper <;> decide

/-- The exact S and A transition tables. Each constructor identifies one digit. -/
inductive Transition : State → State → Type where
  | s0 : Transition .S .S
  | s1 : Transition .S .S
  | s2 : Transition .S .S
  | s3 : Transition .S .A
  | a0 : Transition .A .S
  | a1 : Transition .A .S
  | a2 : Transition .A .S
  | a3 : Transition .A .A
  | a4 : Transition .A .A
  | a5 : Transition .A .A

namespace Transition

/-- Canonical representatives. A matching from A inherits the lower labels.
A singleton/full pair always labels its singleton column zero. -/
def cover : Transition s t → Cover
  | .s0 => (.zero, .zero)
  | .s1 => (.zero, .one)
  | .s2 => (.full, .full)
  | .s3 => (.zero, .full)
  | .a0 => (.zero, .zero)
  | .a1 => (.one, .one)
  | .a2 => (.full, .full)
  | .a3 => (.zero, .one)
  | .a4 => (.zero, .full)
  | .a5 => (.one, .full)

@[simp] theorem next_cover (e : Transition s t) : e.cover.next s = t := by
  cases e <;> rfl

def prepend (e : Transition s t) (p : PosetPath t n) : PosetPath s (n + 1) :=
  match e with
  | .s0 | .a0 => .zero p
  | .s1 | .a1 => .one p
  | .s2 | .a2 => .two p
  | .s3 | .a3 => .three p
  | .a4 => .four p
  | .a5 => .five p

theorem eq_of_relabel {lower upper : Bool} (e : Transition s t) (f : Transition s u)
    (hlo : Allowed s lower) (h : f.cover = e.cover.relabel lower upper) :
    (⟨t, e⟩ : Sigma (Transition s)) = ⟨u, f⟩ := by
  cases e <;> cases f <;> first
  | rfl
  | cases lower <;> cases upper <;> (try simp [Allowed] at hlo) <;> cases h

end Transition

/-- The computational choice of representative and its two relabeling bits. -/
structure NormalCover (s : State) (c : Cover) where
  target : State
  transition : Transition s target
  lower : Bool
  upper : Bool
  lower_allowed : Allowed s lower
  relabeled : transition.cover = c.relabel lower upper

def normalizeCover : (s : State) → (c : Cover) → NormalCover s c
  | .S, (.zero, .zero) => ⟨.S, .s0, false, false, by decide, rfl⟩
  | .S, (.zero, .one)  => ⟨.S, .s1, false, false, by decide, rfl⟩
  | .S, (.zero, .full) => ⟨.A, .s3, false, false, by decide, rfl⟩
  | .S, (.one, .zero)  => ⟨.S, .s1, false, true, by decide, rfl⟩
  | .S, (.one, .one)   => ⟨.S, .s0, true, false, by decide, rfl⟩
  | .S, (.one, .full)  => ⟨.A, .s3, true, false, by decide, rfl⟩
  | .S, (.full, .zero) => ⟨.A, .s3, false, true, by decide, rfl⟩
  | .S, (.full, .one)  => ⟨.A, .s3, true, true, by decide, rfl⟩
  | .S, (.full, .full) => ⟨.S, .s2, false, false, by decide, rfl⟩
  | .A, (.zero, .zero) => ⟨.S, .a0, false, false, by decide, rfl⟩
  | .A, (.zero, .one)  => ⟨.A, .a3, false, false, by decide, rfl⟩
  | .A, (.zero, .full) => ⟨.A, .a4, false, false, by decide, rfl⟩
  | .A, (.one, .zero)  => ⟨.A, .a3, false, true, by decide, rfl⟩
  | .A, (.one, .one)   => ⟨.S, .a1, false, false, by decide, rfl⟩
  | .A, (.one, .full)  => ⟨.A, .a5, false, false, by decide, rfl⟩
  | .A, (.full, .zero) => ⟨.A, .a4, false, true, by decide, rfl⟩
  | .A, (.full, .one)  => ⟨.A, .a5, false, true, by decide, rfl⟩
  | .A, (.full, .full) => ⟨.S, .a2, false, false, by decide, rfl⟩

/-- The cover matrices in order from rank 1 upwards. -/
inductive CoverDiagram : Nat → Type where
  | nil : CoverDiagram 0
  | cons : Cover → CoverDiagram n → CoverDiagram (n + 1)

namespace CoverDiagram

/-- A consistent choice of independent layer swaps, with its bottom and top
swaps exposed. The middle bit is shared by the two adjoining cover matrices. -/
def Relabels : (d e : CoverDiagram n) → (lower upper : Bool) → Prop
  | .nil, .nil, lower, upper => lower = upper
  | .cons c d, .cons k e, lower, upper =>
    ∃ middle, k = c.relabel lower middle ∧ Relabels d e middle upper

theorem relabels_refl (d : CoverDiagram n) : Relabels d d false false := by
  induction d with
  | nil => rfl
  | cons c d ih => exact ⟨false, (Cover.relabel_id c).symm, ih⟩

private theorem xor_self_bool (a : Bool) : (a ^^ a) = false := by cases a <;> rfl

theorem relabels_symm {d e : CoverDiagram n} {lower upper : Bool}
    (h : Relabels d e lower upper) : Relabels e d lower upper := by
  induction d generalizing lower upper with
  | nil => cases e; exact h
  | cons c d ih =>
    cases e with
    | cons k e =>
      obtain ⟨middle, rfl, h⟩ := h
      refine ⟨middle, ?_, ih h⟩
      rw [Cover.relabel_relabel, xor_self_bool, xor_self_bool, Cover.relabel_id]

theorem relabels_trans {d e f : CoverDiagram n} {a b u v : Bool}
    (h : Relabels d e a b) (h' : Relabels e f u v) :
    Relabels d f (a ^^ u) (b ^^ v) := by
  induction d generalizing a b u v with
  | nil =>
    cases e
    cases f
    exact congrArg₂ Bool.xor h h'
  | cons c d ih =>
    cases e with
    | cons k e =>
      cases f with
      | cons l f =>
        obtain ⟨middle, rfl, h⟩ := h
        obtain ⟨middle', rfl, h'⟩ := h'
        exact ⟨middle ^^ middle', Cover.relabel_relabel .., ih h h'⟩

def Equivalent (s : State) (d e : CoverDiagram n) : Prop :=
  ∃ lower upper, Allowed s lower ∧ Relabels d e lower upper

def layerSetoid (s : State) (n : Nat) : Setoid (CoverDiagram n) where
  r := Equivalent s
  iseqv := {
    refl d := ⟨false, false, Or.inl rfl, d.relabels_refl⟩
    symm := by
      rintro d e ⟨lower, upper, allowed, h⟩
      exact ⟨lower, upper, allowed, relabels_symm h⟩
    trans := by
      rintro d e f ⟨a, b, ha, h⟩ ⟨u, v, hu, h'⟩
      exact ⟨a ^^ u, b ^^ v, allowed_xor ha hu, relabels_trans h h'⟩ }

def swapFirst : CoverDiagram n → Bool → CoverDiagram n
  | .nil, _ => .nil
  | .cons c d, bit => .cons (c.relabel bit false) d

theorem relabels_swapFirst (d : CoverDiagram n) (b : Bool) :
    ∃ top, Relabels d (d.swapFirst b) b top := by
  cases d with
  | nil => exact ⟨b, rfl⟩
  | cons c d => exact ⟨false, false, rfl, d.relabels_refl⟩

/-- Possible top swaps realized by automorphisms of the whole diagram. -/
def TopSwap (s : State) (d : CoverDiagram n) (upper : Bool) : Prop :=
  ∃ lower, Allowed s lower ∧ Relabels d d lower upper

theorem topSwap_cons (s : State) (c : Cover) (d : CoverDiagram n) (upper : Bool) :
    TopSwap s (.cons c d) upper ↔ TopSwap (c.next s) d upper := by
  constructor
  · rintro ⟨lower, allowed, middle, h, rest⟩
    exact ⟨middle, (allowed_next_iff s c middle).2 ⟨lower, allowed, h.symm⟩, rest⟩
  · rintro ⟨middle, allowed, rest⟩
    obtain ⟨lower, allowed, h⟩ := (allowed_next_iff s c middle).1 allowed
    exact ⟨lower, allowed, middle, h.symm, rest⟩

def finalState (s : State) : CoverDiagram n → State
  | .nil => s
  | .cons c d => finalState (c.next s) d

theorem topSwap_iff (s : State) (d : CoverDiagram n) (bit : Bool) :
    TopSwap s d bit ↔ Allowed (finalState s d) bit := by
  induction d generalizing s with
  | nil =>
    constructor
    · rintro ⟨lower, h, e⟩
      exact e ▸ h
    · exact fun h => ⟨bit, h, rfl⟩
  | cons c d ih => exact (topSwap_cons s c d bit).trans (ih _)

end CoverDiagram

namespace PosetPath

def first (p : PosetPath s (n + 1)) : Σ t, Transition s t × PosetPath t n :=
  match p with
  | @PosetPath.zero _ s p =>
    match s with | .S => ⟨.S, .s0, p⟩ | .A => ⟨.S, .a0, p⟩
  | @PosetPath.one _ s p =>
    match s with | .S => ⟨.S, .s1, p⟩ | .A => ⟨.S, .a1, p⟩
  | @PosetPath.two _ s p =>
    match s with | .S => ⟨.S, .s2, p⟩ | .A => ⟨.S, .a2, p⟩
  | @PosetPath.three _ s p =>
    match s with | .S => ⟨.A, .s3, p⟩ | .A => ⟨.A, .a3, p⟩
  | .four p => ⟨.A, .a4, p⟩
  | .five p => ⟨.A, .a5, p⟩

theorem prepend_first (p : PosetPath s (n + 1)) :
    p.first.2.1.prepend p.first.2.2 = p := by
  cases p <;> first | rfl | cases s <;> rfl

/-- Realize the digit sequence as its canonical cover matrices. -/
def toDiagram : {n : Nat} → PosetPath s n → CoverDiagram n
  | 0, _ => .nil
  | _ + 1, p => .cons p.first.2.1.cover (toDiagram p.first.2.2)

@[simp] theorem toDiagram_prepend (e : Transition s t) (p : PosetPath t n) :
    (e.prepend p).toDiagram = .cons e.cover p.toDiagram := by
  cases e <;> rfl

theorem eq_of_diagram_equivalent {p q : PosetPath s n}
    (h : CoverDiagram.Equivalent s p.toDiagram q.toDiagram) : p = q := by
  induction n generalizing s with
  | zero => cases p; cases q; rfl
  | succ n ih =>
    obtain ⟨t, e, p', rfl⟩ : ∃ (t : State) (e : Transition s t) (p' : PosetPath t n), e.prepend p' = p :=
      ⟨p.first.1, p.first.2.1, p.first.2.2, p.prepend_first⟩
    obtain ⟨u, f, q', rfl⟩ : ∃ (u : State) (f : Transition s u) (q' : PosetPath u n), f.prepend q' = q :=
      ⟨q.first.1, q.first.2.1, q.first.2.2, q.prepend_first⟩
    simp only [toDiagram_prepend] at h
    obtain ⟨lower, upper, hlo, middle, he, hrest⟩ := h
    have hs := e.eq_of_relabel f hlo he
    cases hs
    have hm : Allowed t middle := e.next_cover ▸
      (allowed_next_iff s e.cover middle).2 ⟨lower, hlo, he.symm⟩
    rw [ih ⟨middle, upper, hm, hrest⟩]

end PosetPath

namespace CoverDiagram

/-- Normalize the bottom cover using the incoming state. Apply the chosen
upper relabeling to the adjoining cover before recursively normalizing it. -/
def normalize (s : State) : CoverDiagram n → PosetPath s n :=
  match n with
  | 0 => fun _ => .nil
  | _ + 1 => fun
    | .cons c d =>
      let a := normalizeCover s c
      a.transition.prepend (normalize a.target (d.swapFirst a.upper))

theorem normalize_sound (s : State) (d : CoverDiagram n) :
    Equivalent s d (d.normalize s).toDiagram := by
  induction n generalizing s with
  | zero => cases d; exact (layerSetoid s 0).iseqv.refl _
  | succ n ih =>
    cases d with
    | cons c d =>
      let a := normalizeCover s c
      change Equivalent s (.cons c d)
        ((a.transition.prepend (normalize a.target (d.swapFirst a.upper))).toDiagram)
      rw [PosetPath.toDiagram_prepend]
      obtain ⟨endSwap, h₁⟩ := d.relabels_swapFirst a.upper
      obtain ⟨b, top, hb, h₂⟩ := ih a.target (d.swapFirst a.upper)
      have hb' : Allowed (a.transition.cover.next s) b := a.transition.next_cover.symm ▸ hb
      obtain ⟨lower', hlo', he⟩ := (allowed_next_iff s a.transition.cover b).1 hb'
      refine ⟨a.lower ^^ lower', endSwap ^^ top, allowed_xor a.lower_allowed hlo',
        a.upper ^^ b, ?_, relabels_trans h₁ h₂⟩
      rw [← Cover.relabel_relabel, ← a.relabeled, he]

/-- The explicit path/cover-diagram correspondence modulo every layer swap.
The incoming state S permits the swap of the rank-1 pair. -/
def pathDiagramEquiv (s : State) (n : Nat) :
    PosetPath s n ≃ Quotient (layerSetoid s n) where
  toFun p := Quotient.mk _ p.toDiagram
  invFun := Quotient.lift (normalize s) (by
    intro d e h
    let rel := (layerSetoid s n).iseqv
    exact PosetPath.eq_of_diagram_equivalent
      (rel.trans (rel.symm (normalize_sound s d)) (rel.trans h (normalize_sound s e))))
  left_inv p := PosetPath.eq_of_diagram_equivalent
    ((layerSetoid s n).iseqv.symm (normalize_sound s p.toDiagram))
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro d
    exact Quotient.sound ((layerSetoid s n).iseqv.symm (normalize_sound s d))

end CoverDiagram

/-- Compose the registered recoding and canonical column normalization. -/
def wordsCoverClassesEquiv (n : Nat) :
    TerminalWords n ≃ Quotient (CoverDiagram.layerSetoid .S n) :=
  (wordPosetPathEquiv n).trans (CoverDiagram.pathDiagramEquiv .S n)

end ClarkeDavisHigashitani
