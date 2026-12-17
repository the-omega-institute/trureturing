/- GID: D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Alternating paths recover the original count fibres. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate

/-! A finite alternating-path construction and descending recovery of count fibres. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation

open Function

section AlternatingPaths

variable {X : Type*} {source target : X → Prop}

/-- Follow a partial bijection when its forward edge exists. A terminal vertex
stays fixed, so a common finite fuel bound can be used in both directions. -/
private def advance [DecidablePred source] (e : {x // source x} ≃ {x // target x})
    (x : X) : X :=
  if h : source x then (e ⟨x, h⟩).val else x

private theorem advance_of_mem [DecidablePred source]
    (e : {x // source x} ≃ {x // target x}) {x : X} (h : source x) :
    advance e x = (e ⟨x, h⟩).val :=
  dite_eq_left h

private theorem advance_of_not_mem [DecidablePred source]
    (e : {x // source x} ≃ {x // target x}) {x : X} (h : ¬source x) :
    advance e x = x :=
  dite_eq_right h

private theorem reverse_advance [DecidablePred source] [DecidablePred target]
    (e : {x // source x} ≃ {x // target x}) {x : X} (h : source x) :
    advance e.symm (advance e x) = x := by
  rw [advance_of_mem e h, advance_of_mem e.symm (e ⟨x, h⟩).property]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h⟩)

/-- If the walk has no incoming edge at its start, applying the same amount of
reverse fuel returns to that start, where any remaining reverse steps fix it. -/
private theorem reverse_iterate [DecidablePred source] [DecidablePred target]
    (e : {x // source x} ≃ {x // target x}) {x : X} (hx : ¬target x) (n : ℕ) :
    (advance e.symm)^[n] ((advance e)^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (f := advance e)]
    by_cases h : source ((advance e)^[n] x)
    · rw [iterate_succ_apply (f := advance e.symm), reverse_advance e h]
      exact ih
    · rw [advance_of_not_mem e h, iterate_succ_apply' (f := advance e.symm), ih]
      exact advance_of_not_mem e.symm hx

/-- A prefix that can still advance contains no repeated vertices. A repeat
can be pulled back along inverse edges until it gives an incoming edge at the start. -/
private theorem no_repeat [DecidablePred source] [DecidablePred target]
    (e : {x // source x} ≃ {x // target x}) {x : X} (hx : ¬target x) {n : ℕ}
    (hprefix : ∀ i ≤ n, source ((advance e)^[i] x))
    (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
    (advance e)^[i] x ≠ (advance e)^[j] x := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [iterate_zero_apply, iterate_succ_apply',
        advance_of_mem e (hprefix j (by omega))]
      exact fun heq => hx (heq ▸ (e ⟨_, hprefix j (by omega)⟩).property)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [iterate_succ_apply', iterate_succ_apply']
      intro heq
      have h := congrArg (advance e.symm) heq
      rw [reverse_advance e (hprefix i (by omega)),
        reverse_advance e (hprefix j (by omega))] at h
      exact ih j (by omega) (by omega) h

private theorem iterate_stops [Fintype X] [DecidablePred source] [DecidablePred target]
    (e : {x // source x} ≃ {x // target x}) {x : X} (hx : ¬target x) :
    ¬source ((advance e)^[Fintype.card X] x) := by
  intro hn
  have hprefix (i : ℕ) (hi : i ≤ Fintype.card X) : source ((advance e)^[i] x) := by
    by_contra h
    have heq : (advance e)^[Fintype.card X] x = (advance e)^[i] x := by
      rw [show Fintype.card X = (Fintype.card X - i) + i by omega, iterate_add_apply]
      exact iterate_fixed (advance_of_not_mem e h) _
    exact h (heq ▸ hn)
  let orbit (i : Fin (Fintype.card X + 1)) : X := (advance e)^[i.val] x
  have hinj : Injective orbit := by
    intro i j heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (no_repeat e hx hprefix _ _ hlt (by omega) heq).elim
    · exact he
    · exact (no_repeat e hx hprefix _ _ hgt (by omega) heq.symm).elim
  have h := Fintype.card_le_of_injective orbit hinj
  rw [Fintype.card_fin] at h
  omega

private def partialBijectionEndpoints [Fintype X]
    [DecidablePred source] [DecidablePred target]
    (e : {x // source x} ≃ {x // target x}) : {x // ¬target x} ≃ {x // ¬source x} where
  toFun x := ⟨(advance e)^[Fintype.card X] x.val, iterate_stops e x.property⟩
  invFun x := ⟨(advance e.symm)^[Fintype.card X] x.val, iterate_stops e.symm x.property⟩
  left_inv x := Subtype.ext (reverse_iterate e x.property _)
  right_inv x := Subtype.ext (reverse_iterate e.symm x.property _)

/-- Cancel a matching `H` between the matched vertices against the full
matching `F`. In left-side coordinates, each forward step is `H⁻¹ ∘ F`
and the final application of `F` gives the right endpoint. The inverse starts
with `F⁻¹` and takes steps `F⁻¹ ∘ H` until it reaches a left endpoint. -/
def unmatchedEquiv {A B : Type*} [Fintype A] {p : A → Prop} {q : B → Prop}
    [DecidablePred p] [DecidablePred q] (F : A ≃ B) (H : {a // p a} ≃ {b // q b}) :
    {a // ¬p a} ≃ {b // ¬q b} :=
  let step : {a // q (F a)} ≃ {a // p a} :=
    (F.subtypeEquivOfSubtype (p := q)).trans H.symm
  (partialBijectionEndpoints step).trans (F.subtypeEquivOfSubtype (p := fun b => ¬q b))

end AlternatingPaths

section CountFibers

/-- Labels on occupied sizes, with two distinct neutral labels. -/
inductive Label where
  | plus | minus | left | right
  deriving DecidableEq

instance : Fintype Label where
  elems := {.plus, .minus, .left, .right}
  complete l := by cases l <;> simp

def Label.charge : Label → ℤ
  | .plus => 1
  | .minus => -1
  | .left => 0
  | .right => 0

abbrev Word (j : ℕ) := Fin j → Label

def wordCharge {j : ℕ} (w : Word j) : ℤ :=
  ∑ i, (w i).charge

private theorem labelCharge_le_one (l : Label) : l.charge ≤ 1 := by
  cases l <;> decide

private theorem wordCharge_le {j : ℕ} (w : Word j) : wordCharge w ≤ (j : ℤ) := by
  calc
    wordCharge w ≤ ∑ _i : Fin j, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => labelCharge_le_one (w i))
    _ = j := by simp

private theorem allPlus_charge (j : ℕ) : wordCharge (fun _ : Fin j => Label.plus) = j := by
  simp [wordCharge, Label.charge]

private theorem eq_allPlus {j : ℕ} {w : Word j} (h : wordCharge w = (j : ℤ)) :
    w = fun _ => Label.plus := by
  funext i
  by_contra hn
  have hlt : (w i).charge < 1 := by
    cases hl : w i <;> simp_all [Label.charge]
  have hs : wordCharge w < ∑ _i : Fin j, (1 : ℤ) :=
    Finset.sum_lt_sum (fun m _ => labelCharge_le_one (w m)) ⟨i, Finset.mem_univ i, hlt⟩
  simp [h] at hs

variable {N : ℕ}

/-- A count-tagged object with one ordered label for each occupied size. -/
abbrev Labeled (A : Fin (N + 1) → Type*) :=
  Σ j : Fin (N + 1), A j × Word j

def charge {A : Fin (N + 1) → Type*} (x : Labeled A) : ℤ :=
  wordCharge x.2.2

private abbrev ChargedWord (j k : ℕ) := {w : Word j // wordCharge w = (k : ℤ)}

private abbrev ChargeFiber (A : Fin (N + 1) → Type*) (k : Fin (N + 1)) :=
  Σ j : Fin (N + 1), A j × ChargedWord j k

private def chargeSubtypeEquiv (A : Fin (N + 1) → Type*) (k : Fin (N + 1)) :
    {x : Labeled A // charge x = (k.val : ℤ)} ≃ ChargeFiber A k where
  toFun x := ⟨x.val.1, x.val.2.1, ⟨x.val.2.2, x.property⟩⟩
  invFun x := ⟨⟨x.1, x.2.1, x.2.2.val⟩, x.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def endpointsAtCount (A : Fin (N + 1) → Type*) (k : Fin (N + 1)) :
    {x : ChargeFiber A k // ¬k < x.1} ≃ A k := by
  letI : Unique (ChargedWord k k) :=
    ⟨⟨⟨fun _ => Label.plus, allPlus_charge k⟩⟩,
      fun w => Subtype.ext (eq_allPlus w.property)⟩
  let indexEquiv : {x : ChargeFiber A k // ¬k < x.1} ≃
      {x : ChargeFiber A k // x.1 = k} :=
    Equiv.subtypeEquivRight fun x => by
      have hcharge := wordCharge_le x.2.2.val
      rw [x.2.2.property] at hcharge
      have hle : k.val ≤ x.1.val := by omega
      constructor
      · intro hn
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_not_gt hn) hle
      · intro he
        rw [he]
        exact lt_irrefl k
  exact indexEquiv.trans ((Equiv.sigmaSubtype k).trans (Equiv.prodUnique _ _))

/-- At charge `k`, the matching at larger counts applies the already
constructed equivalence to the object and copies the label word verbatim. -/
private def higherMatching {A B : Fin (N + 1) → Type*} (k : Fin (N + 1))
    (higher : ∀ j : Fin (N + 1), k < j → A j ≃ B j) :
    {x : ChargeFiber A k // k < x.1} ≃ {x : ChargeFiber B k // k < x.1} :=
  (Equiv.subtypeSigmaEquiv (fun j => A j × ChargedWord j k) (k < ·)).trans
    ((Equiv.sigmaCongrRight fun (j : {j : Fin (N + 1) // k < j}) =>
      (higher j.val j.property).prodCongr (Equiv.refl _)).trans
      (Equiv.subtypeSigmaEquiv (fun j => B j × ChargedWord j k) (k < ·)).symm)

/-- Recover the equivalence at count `k` from a charge-preserving bijection of
labeled objects by descending through the finite count range. -/
def countEquiv {A B : Fin (N + 1) → Type*} [∀ j, Fintype (A j)]
    (F : Labeled A ≃ Labeled B) (preservesCharge : ∀ x, charge (F x) = charge x)
    (k : Fin (N + 1)) : A k ≃ B k :=
  let Fk : ChargeFiber A k ≃ ChargeFiber B k :=
    (chargeSubtypeEquiv A k).symm.trans
      ((F.subtypeEquiv fun x => by rw [preservesCharge x]).trans (chargeSubtypeEquiv B k))
  let Hk := higherMatching k (fun j _ => countEquiv F preservesCharge j)
  (endpointsAtCount A k).symm.trans
    ((unmatchedEquiv Fk Hk).trans (endpointsAtCount B k))
termination_by N - k.val
decreasing_by
  have _hj := j.isLt
  have _hlt : k.val < j.val := ‹k < j›
  omega

end CountFibers

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation
