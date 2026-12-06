/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PortObservableContraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PortObservableContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Visible raw pair connectivity contracts exactly through a named exterior port signature. -/

import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic

namespace VisibleClosure
open Relation

variable {V H W : Type*}
inductive network (r : V → V → Prop) (s : H → H → Prop)
    (a : W → V) (b : W → H) : V ⊕ H → V ⊕ H → Prop
  | vis {x y} : r x y → network r s a b (.inl x) (.inl y)
  | hid {x y} : s x y → network r s a b (.inr x) (.inr y)
  | attach (w : W) : network r s a b (.inl (a w)) (.inr (b w))

def observed (r : V → V → Prop) (s : H → H → Prop)
    (a : W → V) (b : W → H) (x y : V) : Prop :=
  r x y ∨ ∃ i j, x = a i ∧ y = a j ∧ EqvGen s (b i) (b j)

def classes {A : Type*} (s : A → A → Prop) : Setoid A :=
  ⟨EqvGen s, ⟨EqvGen.refl, fun h => EqvGen.symm _ _ h, fun h k => EqvGen.trans _ _ _ h k⟩⟩

variable (r : V → V → Prop) (s : H → H → Prop) (a : W → V) (b : W → H)

/-- Eliminate the hidden graph, retaining only its connectivity between named ports.
Neither connectedness nor attachment of all hidden components is required. -/
theorem exact_visible (x y : V) :
    EqvGen (network r s a b) (.inl x) (.inl y) ↔ EqvGen (observed r s a b) x y := by
  classical
  let O := classes (observed r s a b)
  let S := classes s
  let portFor (q : Quotient S) := ∃ w, Quotient.mk S (b w) = q
  let label (q : Quotient S) : Quotient O ⊕ Quotient S :=
    if h : portFor q then .inl (Quotient.mk O (a (Classical.choose h))) else .inr q
  let f : V ⊕ H → Quotient O ⊕ Quotient S :=
    Sum.elim (fun u => .inl (Quotient.mk O u)) (fun u => label (Quotient.mk S u))
  have hlabel (i : W) : label (Quotient.mk S (b i)) = .inl (Quotient.mk O (a i)) := by
    have hi : portFor (Quotient.mk S (b i)) := ⟨i, rfl⟩
    change (if h : portFor (Quotient.mk S (b i)) then _ else _) = _
    rw [dite_eq_left hi]
    apply congrArg Sum.inl
    apply Quotient.sound
    exact .rel _ _ (Or.inr ⟨_, _, rfl, rfl, Quotient.exact (Classical.choose_spec hi)⟩)
  have arrow {u v} (e : network r s a b u v) : f u = f v := by
    cases e with
    | vis e => exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inl e)))
    | hid e => exact congrArg label (Quotient.sound (.rel _ _ e))
    | attach w => exact (hlabel w).symm
  constructor
  · intro p
    have eq {u v} (h : EqvGen (network r s a b) u v) : f u = f v := by
      induction h with
      | rel u v e => exact arrow e
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact Quotient.exact (Sum.inl.inj (eq p))
  · intro p
    have hide {u v} (h : EqvGen s u v) : EqvGen (network r s a b) (.inr u) (.inr v) := by
      induction h with
      | rel u v e => exact .rel _ _ (.hid e)
      | refl u => exact .refl _
      | symm u v _ ih => exact .symm _ _ ih
      | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    induction p with
    | rel u v e =>
      rcases e with e | ⟨i,j,rfl,rfl,e⟩
      · exact .rel _ _ (.vis e)
      · exact .trans _ _ _ (.rel _ _ (.attach i))
          (.trans _ _ _ (hide e) (.symm _ _ (.rel _ _ (.attach j))))
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable {r s a b}

/-- Any exterior with the same port-to-port equivalence is interchangeable in all
visible raw-pair probes, even with different vertex types and hidden cycles. -/
theorem substitute {K : Type*} (t : K → K → Prop) (c : W → K)
    (agree : ∀ i j, EqvGen s (b i) (b j) ↔ EqvGen t (c i) (c j)) (x y : V) :
    EqvGen (network r s a b) (.inl x) (.inl y) ↔
      EqvGen (network r t a c) (.inl x) (.inl y) := by
  rw [exact_visible, exact_visible]
  have ee : observed r s a b = observed r t a c := by
    funext u v
    apply propext
    simp only [observed,agree]
  rw [ee]

#print axioms exact_visible
#print axioms substitute
end VisibleClosure

namespace VisibleClosure
open Relation

theorem mapClosure {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (h : ∀ a b, r a b → EqvGen s (f a) (f b))
    {a b} (p : EqvGen r a b) : EqvGen s (f a) (f b) := by
  induction p with
  | rel x y e => exact h x y e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def wired {H W : Type*} (s : H → H → Prop) (e : W → W → Prop)
    (pin : W → H) (x y : H) : Prop :=
  s x y ∨ ∃ u v, e u v ∧ x = pin u ∧ y = pin v

/-- Splitting a wire into named, re-attachable port proxies is semantics preserving.
The only intrinsic information needed on each port is its connectivity to other ports. -/
theorem exact_rewire {H W : Type*} (s : H → H → Prop) (e : W → W → Prop)
    (pin : W → H) (x y : W) :
    EqvGen (wired s e pin) (pin x) (pin y) ↔
      EqvGen (fun i j => e i j ∨ EqvGen s (pin i) (pin j)) x y := by
  have raw (i j : H) (p : wired s e pin i j) :
      EqvGen (network e s id pin) (.inr i) (.inr j) := by
    rcases p with p | ⟨u,v,p,rfl,rfl⟩
    · exact .rel _ _ (.hid p)
    · exact .trans _ _ _ (.symm _ _ (.rel _ _ (.attach u)))
        (.trans _ _ _ (.rel _ _ (.vis p)) (.rel _ _ (.attach v)))
  have proxy (i j : W ⊕ H) (p : network e s id pin i j) :
      EqvGen (wired s e pin) (Sum.elim pin id i) (Sum.elim pin id j) := by
    cases p with
    | vis p => exact .rel _ _ (Or.inr ⟨_,_,p,rfl,rfl⟩)
    | hid p => exact .rel _ _ (Or.inl p)
    | attach w => exact .refl _
  have hobs : observed e s id pin = fun i j => e i j ∨ EqvGen s (pin i) (pin j) := by
    funext i j
    apply propext
    simp [observed]
  rw [← hobs, ← exact_visible]
  constructor
  · intro p
    exact .trans _ _ _ (.rel _ _ (.attach x))
      (.trans _ _ _ (mapClosure Sum.inr raw p) (.symm _ _ (.rel _ _ (.attach y))))
  · exact mapClosure (Sum.elim pin id) proxy

#print axioms exact_rewire
end VisibleClosure


namespace PortBlock
open Relation VisibleClosure

structure Block (P : Type) where
  Node : Type
  step : Node → Node → Prop
  pin : P → Node

def sig {P : Type} (B : Block P) (x y : P) : Prop :=
  EqvGen B.step (B.pin x) (B.pin y)

def sumRel {A B : Type} (r : A → A → Prop) (s : B → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => r a b
  | .inr a, .inr b => s a b
  | _, _ => False

theorem sumClosure {A B : Type} (r : A → A → Prop) (s : B → B → Prop) (x y : A ⊕ B) :
    EqvGen (sumRel r s) x y ↔ sumRel (EqvGen r) (EqvGen s) x y := by
  constructor
  · intro h
    induction h with
    | rel x y e =>
      cases x <;> cases y
      · exact .rel _ _ e
      · exact e
      · exact e
      · exact .rel _ _ e
    | refl x =>
      cases x <;> exact .refl _
    | symm x y _ ih =>
      cases x <;> cases y
      · exact .symm _ _ ih
      · exact ih
      · exact ih
      · exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ =>
      cases x <;> cases y <;> cases z
      · exact .trans _ _ _ ih₁ ih₂
      · exact ih₂
      · exact ih₁.elim
      · exact ih₁
      · exact ih₁
      · exact ih₁.elim
      · exact ih₂
      · exact .trans _ _ _ ih₁ ih₂
  · intro h
    cases x <;> cases y
    · exact mapClosure Sum.inl (fun u v e => .rel _ _ e) h
    · exact h.elim
    · exact h.elim
    · exact mapClosure Sum.inr (fun u v e => .rel _ _ e) h

@[reducible] def join {P Q R : Type} (B : Block P) (C : Block Q)
    (wire : P ⊕ Q → P ⊕ Q → Prop) (out : R → P ⊕ Q) : Block R :=
  ⟨B.Node ⊕ C.Node, wired (sumRel B.step C.step) wire (Sum.map B.pin C.pin),
    Sum.map B.pin C.pin ∘ out⟩

/-- The pair signature of a glued block is calculated on the port labels alone. -/
theorem joinSig {P Q R : Type} (B : Block P) (C : Block Q)
    (wire : P ⊕ Q → P ⊕ Q → Prop) (out : R → P ⊕ Q) (x y : R) :
    sig (join B C wire out) x y ↔
      EqvGen (fun u v => wire u v ∨ sumRel (sig B) (sig C) u v) (out x) (out y) := by
  unfold sig join
  dsimp only [Function.comp_apply]
  rw [exact_rewire]
  have h (u v : P ⊕ Q) :
      EqvGen (sumRel B.step C.step) (Sum.map B.pin C.pin u) (Sum.map B.pin C.pin v) ↔
        sumRel (sig B) (sig C) u v := by
    rw [sumClosure]
    cases u <;> cases v <;> rfl
  simp only [h]
  rfl

theorem joinCongr {P Q R : Type} {B B' : Block P} {C C' : Block Q}
    (l : sig B = sig B') (r : sig C = sig C')
    (wire : P ⊕ Q → P ⊕ Q → Prop) (out : R → P ⊕ Q) :
    sig (join B C wire out) = sig (join B' C' wire out) := by
  funext x y
  apply propext
  rw [joinSig, joinSig, l, r]

#print axioms joinSig
end PortBlock
