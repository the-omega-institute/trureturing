/- GID: D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Weight halving with exact distinct-size count and a reverse map. -/

import D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaHalving
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! A coefficientwise bijection for Chern–Eichhorn–Fu–Sellers, equation (6.1), at every weight and distinct-size count. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel (OddSize Designated DesignatedOdd designatedWeight designatedCharge)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel (DecoratedInput DecoratedOutput decoratedPairWeight decoratedPairCharge)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation (Label Word Labeled wordCharge)
open scoped BigOperators

noncomputable section

/-- The copies of one size, recording how many lie on each side of its mark.
The occupied record `marked a b` has multiplicity `a + b + 1` and mark `a + 1`. -/
inductive Part where
  | absent
  | marked (before after : ℕ)
  deriving DecidableEq

instance : Zero Part := ⟨.absent⟩

def Part.multiplicity : Part → ℕ
  | .absent => 0
  | .marked a b => a + b + 1

/-- The paper's designated odd partitions in finite multiplicity notation. -/
abbrev PDO := OddSize →₀ Part

noncomputable def weight (p : PDO) : ℕ :=
  ∑ d ∈ p.support, d.val * (p d).multiplicity

abbrev divCount (p : PDO) : ℕ := p.support.card

noncomputable def pairWeight (p : PDO × PDO) : ℕ := weight p.1 + weight p.2

abbrev pairCount (p : PDO × PDO) : ℕ := divCount p.1 + divCount p.2

private theorem size_pos (d : OddSize) : 0 < d.val := by
  have := d.property
  omega

private theorem multiplicity_pos {x : Part} (hx : x ≠ 0) : 0 < x.multiplicity := by
  cases x with
  | absent => exact (hx rfl).elim
  | marked a b => simp [Part.multiplicity]

private theorem term_le_weight (p : PDO) {d : OddSize} (h : d ∈ p.support) :
    d.val * (p d).multiplicity ≤ weight p :=
  Finset.single_le_sum (f := fun e => e.val * (p e).multiplicity) (fun _ _ => Nat.zero_le _) h

private theorem size_le_weight (p : PDO) {d : OddSize} (h : d ∈ p.support) :
    d.val ≤ weight p :=
  (Nat.le_mul_of_pos_right _ (multiplicity_pos (Finsupp.mem_support_iff.mp h))).trans
    (term_le_weight p h)

private theorem multiplicity_le_weight (p : PDO) (d : OddSize) :
    (p d).multiplicity ≤ weight p := by
  by_cases h : d ∈ p.support
  · exact (Nat.le_mul_of_pos_left _ (size_pos d)).trans (term_le_weight p h)
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Nat.zero_le _

private theorem divCount_le_weight (p : PDO) : divCount p ≤ weight p := by
  calc
    divCount p = ∑ _d ∈ p.support, (1 : ℕ) := by simp
    _ ≤ weight p := Finset.sum_le_sum fun d hd =>
      (size_pos d).trans_le (Nat.le_mul_of_pos_right _
        (multiplicity_pos (Finsupp.mem_support_iff.mp hd)))

private def partCode (N : ℕ) (x : Part) (h : x.multiplicity ≤ N) :
    Option (Fin (N + 1) × Fin (N + 1)) :=
  match x with
  | .absent => none
  | .marked a b => some (⟨a, by simp [Part.multiplicity] at h; omega⟩,
                         ⟨b, by simp [Part.multiplicity] at h; omega⟩)

private theorem partCode_injective {N : ℕ} {x y : Part}
    (hx : x.multiplicity ≤ N) (hy : y.multiplicity ≤ N)
    (h : partCode N x hx = partCode N y hy) : x = y := by
  cases x <;> cases y <;> simp [partCode, Fin.ext_iff] at h ⊢
  exact h

private def boundedCode (N : ℕ) (p : {p : PDO // weight p ≤ N})
    (d : Fin (N + 1)) : Option (Fin (N + 1) × Fin (N + 1)) :=
  if h : d.val % 2 = 1 then
    partCode N (p.val ⟨d.val, h⟩) ((multiplicity_le_weight _ _).trans p.property)
  else none

/-- A partition of weight at most `N` fits in a table indexed by sizes at most
`N`. Each entry records absence or two bounded coordinates for the mark. -/
private noncomputable instance boundedFintype (N : ℕ) : Fintype {p : PDO // weight p ≤ N} :=
  Fintype.ofInjective (boundedCode N) (by
    intro p q h
    apply Subtype.ext
    apply Finsupp.ext
    intro d
    by_cases hd : d.val ≤ N
    · have e := congrFun h ⟨d.val, Nat.lt_succ_of_le hd⟩
      simp only [boundedCode, dite_eq_left d.property] at e
      exact partCode_injective _ _ e
    · have zeroAt (r : {p : PDO // weight p ≤ N}) : r.val d = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm => hd ((size_le_weight _ hm).trans r.property))
      rw [zeroAt p, zeroAt q])

private abbrev InputWeight (n : ℕ) := {p : PDO // weight p = 2 * n}
private abbrev OutputWeight (n : ℕ) := {p : PDO × PDO // pairWeight p = n}

private noncomputable instance inputWeightFintype (n : ℕ) : Fintype (InputWeight n) :=
  Fintype.ofInjective (fun p : InputWeight n => (⟨p.val, p.property.le⟩ :
    {p : PDO // weight p ≤ 2 * n})) (fun _ _ h => Subtype.ext (congrArg (fun q : {q : PDO // weight q ≤ 2 * n} => q.val) h))

private noncomputable instance outputWeightFintype (n : ℕ) : Fintype (OutputWeight n) :=
  Fintype.ofInjective (fun p : OutputWeight n =>
    ((⟨p.val.1, by have h := p.property; unfold pairWeight at h; omega⟩,
     ⟨p.val.2, by have h := p.property; unfold pairWeight at h; omega⟩) :
      {p : PDO // weight p ≤ n} × {p : PDO // weight p ≤ n})) (by
    intro p q h
    exact Subtype.ext (congrArg (fun r => (r.1.val, r.2.val)) h))

private def erasePart : Designated → Part
  | .absent => .absent
  | .marked a b _ => .marked a b

private def attachPart (x : Part) (l : Label) : Designated :=
  match x with
  | .absent => .absent
  | .marked a b => .marked a b (l)

private def readPartLabel : Designated → Label
  | .absent => .plus
  | .marked _ _ l => l

private theorem erasePart_eq_zero (x : Designated) : erasePart x = 0 ↔ x = 0 := by
  change erasePart x = Part.absent ↔ x = Designated.absent
  cases x <;> simp [erasePart]

private def erase (p : DesignatedOdd) : PDO :=
  ⟨p.support, fun d => erasePart (p d), fun d =>
    Finsupp.mem_support_iff.trans (not_congr (erasePart_eq_zero (p d))).symm⟩

@[simp] private theorem erase_support (p : DesignatedOdd) : (erase p).support = p.support := rfl

@[simp] private theorem erase_weight (p : DesignatedOdd) : weight (erase p) = designatedWeight p := by
  unfold weight designatedWeight
  rw [erase_support]
  apply Finset.sum_congr rfl
  intro d _
  change d.val * (erasePart (p d)).multiplicity = _
  cases p d <;> rfl

private def attach (p : PDO) (labels : ↥p.support → Label) : DesignatedOdd :=
  Finsupp.onFinset p.support
    (fun d => if h : d ∈ p.support then attachPart (p d) (labels ⟨d, h⟩) else 0)
    (by intro d; by_cases h : d ∈ p.support <;> simp [h])

@[simp] private theorem erase_attach (p : PDO) (labels : ↥p.support → Label) :
    erase (attach p labels) = p := by
  ext d
  change erasePart (dite _ _ _) = p d
  by_cases h : d ∈ p.support
  · rw [dite_eq_left h]
    cases p d <;> rfl
  · rw [dite_eq_right h, Finsupp.notMem_support_iff.mp h]
    rfl

/-- The concrete label fiber of a partition has one free label at each
occupied size. Its inverse reads those labels back at the same sizes. -/
private def labelFiber (p : PDO) : (↥p.support → Label) ≃ {q : DesignatedOdd // erase q = p} where
  toFun labels := ⟨attach p labels, erase_attach p labels⟩
  invFun q d := readPartLabel (q.val d.val)
  left_inv labels := by
    funext d
    change readPartLabel (dite _ _ _) = labels d
    rw [dite_eq_left d.property]
    have h := Finsupp.mem_support_iff.mp d.property
    cases hp : p d.val with
    | absent => exact (h hp).elim
    | marked a b => exact rfl
  right_inv q := by
    apply Subtype.ext
    apply Finsupp.ext
    intro d
    change (if h : d ∈ p.support then attachPart (p d)
      (readPartLabel (q.val d)) else 0) = q.val d
    have hq : erasePart (q.val d) = p d :=
      congrArg (fun f : PDO => f d) q.property
    by_cases hd : d ∈ p.support
    · rw [dite_eq_left hd, ← hq]
      cases q.val d <;> simp [erasePart, attachPart, readPartLabel]
    · rw [dite_eq_right hd]
      symm
      apply Finsupp.notMem_support_iff.mp
      rwa [← erase_support q.val, q.property]

private theorem labelFiber_charge (p : PDO) (labels : ↥p.support → Label) :
    designatedCharge (labelFiber p labels).val = ∑ d, (labels d).charge := by
  let q := (labelFiber p labels).val
  have hs : q.support = p.support := (erase_support q).symm.trans (congrArg Finsupp.support
    (labelFiber p labels).property)
  change (∑ d ∈ q.support, (q d).charge) = _
  rw [hs, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro d _
  change Designated.charge (dite _ _ _) = _
  rw [dite_eq_left d.property]
  have h := Finsupp.mem_support_iff.mp d.property
  cases hp : p d.val with
  | absent => exact (h hp).elim
  | marked a b => cases labels d <;> rfl

end

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel (DesignatedOdd designatedWeight designatedCharge)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel (DecoratedInput DecoratedOutput decoratedPairWeight decoratedPairCharge)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation (Label Word Labeled wordCharge)
open scoped BigOperators

noncomputable section

/-- Put the labels in increasing order of odd size. -/
private def orderedSizes (p : PDO) : Fin (divCount p) ≃ ↥p.support :=
  (p.support.orderIsoOfFin rfl).toEquiv

private def labelWordEquiv {k : ℕ} {I : Type} (order : Fin k ≃ I) :
    Word k ≃ (I → Label) :=
  order.arrowCongr (Equiv.refl _)

private theorem labelWordEquiv_charge {k : ℕ} {I : Type} [Fintype I]
    (order : Fin k ≃ I) (w : Word k) :
    (∑ i, (labelWordEquiv order w i).charge) = wordCharge w :=
  order.symm.sum_comp (fun i => (w i).charge)

/-- Order the first component's sizes before the second's. A size shared
by both components contributes a separate position in each. -/
private def orderedPairSizes (p : PDO × PDO) :
    Fin (pairCount p) ≃ (↥p.1.support ⊕ ↥p.2.support) :=
  finSumFinEquiv.symm.trans ((orderedSizes p.1).sumCongr (orderedSizes p.2))

private def erasePair (q : DesignatedOdd × DesignatedOdd) : PDO × PDO :=
  (erase q.1, erase q.2)

private def pairLabelFiber (p : PDO × PDO) :
    ((↥p.1.support ⊕ ↥p.2.support) → Label) ≃
      {q : DesignatedOdd × DesignatedOdd // erasePair q = p} where
  toFun labels :=
    ⟨((labelFiber p.1 (labels ∘ Sum.inl)).val, (labelFiber p.2 (labels ∘ Sum.inr)).val),
      Prod.ext (labelFiber p.1 _).property (labelFiber p.2 _).property⟩
  invFun q := Sum.elim
    ((labelFiber p.1).symm ⟨q.val.1, congrArg Prod.fst q.property⟩)
    ((labelFiber p.2).symm ⟨q.val.2, congrArg Prod.snd q.property⟩)
  left_inv labels := by
    funext i
    cases i with
    | inl d =>
      change (labelFiber p.1).symm (labelFiber p.1 (labels ∘ Sum.inl)) d = labels (Sum.inl d)
      exact congrFun ((labelFiber _).symm_apply_apply _) d
    | inr d =>
      change (labelFiber p.2).symm (labelFiber p.2 (labels ∘ Sum.inr)) d = labels (Sum.inr d)
      exact congrFun ((labelFiber _).symm_apply_apply _) d
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((labelFiber p.1).apply_symm_apply
        ⟨q.val.1, congrArg Prod.fst q.property⟩)
    · exact congrArg Subtype.val ((labelFiber p.2).apply_symm_apply
        ⟨q.val.2, congrArg Prod.snd q.property⟩)

private theorem pairLabelFiber_charge (p : PDO × PDO)
    (labels : (↥p.1.support ⊕ ↥p.2.support) → Label) :
    decoratedPairCharge (pairLabelFiber p labels).val = ∑ i, (labels i).charge := by
  change designatedCharge (labelFiber p.1 (labels ∘ Sum.inl)).val +
    designatedCharge (labelFiber p.2 (labels ∘ Sum.inr)).val = _
  rw [labelFiber_charge, labelFiber_charge, Fintype.sum_sum_type]
  rfl

private def eraseInput (n : ℕ) (q : DecoratedInput n) : InputWeight n :=
  ⟨erase q.val, by rw [erase_weight, q.property]⟩

private def eraseOutput (n : ℕ) (q : DecoratedOutput n) : OutputWeight n :=
  ⟨erasePair q.val, by simpa [pairWeight, erasePair, decoratedPairWeight] using q.property⟩

private def inputLabelFiber (n : ℕ) (p : InputWeight n) :
    {q : DesignatedOdd // erase q = p.val} ≃ {q : DecoratedInput n // eraseInput n q = p} where
  toFun q := ⟨⟨q.val, by rw [← erase_weight, q.property, p.property]⟩, Subtype.ext q.property⟩
  invFun q := ⟨q.val.val, congrArg Subtype.val q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def outputLabelFiber (n : ℕ) (p : OutputWeight n) :
    {q : DesignatedOdd × DesignatedOdd // erasePair q = p.val} ≃
      {q : DecoratedOutput n // eraseOutput n q = p} where
  toFun q := ⟨⟨q.val, by
    have h := congrArg pairWeight q.property
    simpa [pairWeight, erasePair, decoratedPairWeight] using h.trans p.property⟩,
      Subtype.ext q.property⟩
  invFun q := ⟨q.val.val, congrArg Subtype.val q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pairCount_le_weight (p : PDO × PDO) : pairCount p ≤ pairWeight p :=
  Nat.add_le_add (divCount_le_weight p.1) (divCount_le_weight p.2)

private abbrev inputIndex (n : ℕ) (p : InputWeight n) : Fin (2 * n + 1) :=
  ⟨divCount p.val, by have h := divCount_le_weight p.val; rw [p.property] at h; omega⟩

private abbrev outputIndex (n : ℕ) (p : OutputWeight n) : Fin (2 * n + 1) :=
  ⟨pairCount p.val, by have h := pairCount_le_weight p.val; rw [p.property] at h; omega⟩

private abbrev CountFiber {N : ℕ} {A : Type} (count : A → Fin (N + 1)) (k : Fin (N + 1)) :=
  {p : A // count p = k}

private def labelWords {N : ℕ} {A B : Type}
    (count : A → Fin (N + 1)) (forget : B → A)
    (labels : ∀ p, Word (count p) ≃ {q : B // forget q = p}) :
    Labeled (CountFiber count) ≃ B :=
  (Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _ |>.symm).trans
    ((Equiv.sigmaAssoc _).symm.trans
      ((Equiv.sigmaCongr (Equiv.sigmaFiberEquiv count) fun jp =>
        ((finCongr (congrArg Fin.val jp.2.property.symm)).arrowCongr
          (Equiv.refl Label)).trans (labels jp.2.val)).trans (Equiv.sigmaFiberEquiv forget)))

private theorem labelWords_charge {N : ℕ} {A B : Type}
    (count : A → Fin (N + 1)) (forget : B → A)
    (labels : ∀ p, Word (count p) ≃ {q : B // forget q = p}) (charge : B → ℤ)
    (preserves : ∀ p w, charge (labels p w).val = wordCharge w)
    (x : Labeled (CountFiber count)) :
    charge (labelWords count forget labels x) = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x := by
  obtain ⟨j, ⟨p, hj⟩, w⟩ := x
  subst j
  exact preserves p w

private def inputWords (n : ℕ) (p : InputWeight n) :
    Word (inputIndex n p) ≃ {q : DecoratedInput n // eraseInput n q = p} :=
  (labelWordEquiv (orderedSizes p.val)).trans
    ((labelFiber p.val).trans (inputLabelFiber n p))

private def outputWords (n : ℕ) (p : OutputWeight n) :
    Word (outputIndex n p) ≃ {q : DecoratedOutput n // eraseOutput n q = p} :=
  (labelWordEquiv (orderedPairSizes p.val)).trans
    ((pairLabelFiber p.val).trans (outputLabelFiber n p))

/-- Write the decorated input as its count, its underlying marked partition,
and its ordered label word. -/
private def labeledInputEquiv (n : ℕ) :
    Labeled (CountFiber (inputIndex n)) ≃ DecoratedInput n :=
  labelWords (inputIndex n) (eraseInput n) (inputWords n)

/-- Write the decorated output as its aggregate count, its underlying ordered
pair of marked partitions, and its ordered label word. -/
private def labeledOutputEquiv (n : ℕ) :
    Labeled (CountFiber (outputIndex n)) ≃ DecoratedOutput n :=
  labelWords (outputIndex n) (eraseOutput n) (outputWords n)

private theorem labeledInputEquiv_charge (n : ℕ) (x : Labeled (CountFiber (inputIndex n))) :
    designatedCharge (labeledInputEquiv n x).val = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x :=
  labelWords_charge (inputIndex n) (eraseInput n) (inputWords n)
    (fun q : DecoratedInput n => designatedCharge q.val) (fun p w => by
      change designatedCharge (labelFiber p.val (labelWordEquiv (orderedSizes p.val) w)).val = _
      rw [labelFiber_charge]
      exact labelWordEquiv_charge (orderedSizes p.val) w) x

private theorem labeledOutputEquiv_charge (n : ℕ) (x : Labeled (CountFiber (outputIndex n))) :
    decoratedPairCharge (labeledOutputEquiv n x).val = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x :=
  labelWords_charge (outputIndex n) (eraseOutput n) (outputWords n)
    (fun q : DecoratedOutput n => decoratedPairCharge q.val) (fun p w => by
      change decoratedPairCharge
        (pairLabelFiber p.val (labelWordEquiv (orderedPairSizes p.val) w)).val = _
      rw [pairLabelFiber_charge]
      exact labelWordEquiv_charge (orderedPairSizes p.val) w) x

/-- Coefficient of `q^n x^k` on the left of (6.1), after applying `U₂`. -/
abbrev Input (n k : ℕ) := {p : PDO // weight p = 2 * n ∧ divCount p = k}

/-- Coefficient of `q^n x^k` in the square on the right of (6.1). -/
abbrev Output (n k : ℕ) := {p : PDO × PDO // pairWeight p = n ∧ pairCount p = k}

private def inputFiber (n : ℕ) (k : Fin (2 * n + 1)) :
    Input n k ≃ CountFiber (inputIndex n) k where
  toFun p := ⟨⟨p.val, p.property.1⟩, Fin.ext p.property.2⟩
  invFun p := ⟨p.val.val, p.val.property, congrArg Fin.val p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def outputFiber (n : ℕ) (k : Fin (2 * n + 1)) :
    Output n k ≃ CountFiber (outputIndex n) k where
  toFun p := ⟨⟨p.val, p.property.1⟩, Fin.ext p.property.2⟩
  invFun p := ⟨p.val.val, p.val.property, congrArg Fin.val p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance countFiberFintype {N : ℕ} {A : Type} [Fintype A]
    (count : A → Fin (N + 1)) (k : Fin (N + 1)) : Fintype (CountFiber count k) :=
  Fintype.ofInjective (fun p => p.val) Subtype.val_injective

instance inputFintype (n k : ℕ) : Fintype (Input n k) :=
  Fintype.ofInjective (fun p : Input n k => (⟨p.val, p.property.1⟩ : InputWeight n))
    (fun _ _ h => Subtype.ext (congrArg (fun q : InputWeight n => q.val) h))

instance outputFintype (n k : ℕ) : Fintype (Output n k) :=
  Fintype.ofInjective (fun p : Output n k => (⟨p.val, p.property.1⟩ : OutputWeight n))
    (fun _ _ h => Subtype.ext (congrArg (fun q : OutputWeight n => q.val) h))

private theorem inputEmpty_of_count_gt (n k : ℕ) (h : 2 * n < k) : IsEmpty (Input n k) :=
  ⟨fun p => (Nat.not_lt_of_ge ((p.property.2 ▸ divCount_le_weight p.val).trans_eq
    p.property.1)) h⟩

private theorem outputEmpty_of_count_gt (n k : ℕ) (h : n < k) : IsEmpty (Output n k) :=
  ⟨fun p => (Nat.not_lt_of_ge ((p.property.2 ▸ pairCount_le_weight p.val).trans_eq
    p.property.1)) h⟩

/-- The equivalence for each coefficient of (6.1). Its inverse traverses the
same alternating matching in reverse, using the inverse decorated map. -/
def exactEquiv (n k : ℕ) : Input n k ≃ Output n k := by
  by_cases hk : k ≤ 2 * n
  · let i : Fin (2 * n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (inputFiber n i).trans
      ((D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel.countAtWeight (labeledInputEquiv n) (labeledOutputEquiv n)
        (labeledInputEquiv_charge n) (labeledOutputEquiv_charge n) i).trans (outputFiber n i).symm)
  · letI := inputEmpty_of_count_gt n k (by omega)
    letI := outputEmpty_of_count_gt n k (by omega)
    exact Equiv.equivOfIsEmpty _ _

-- The named resolution retains the equivalence whose maps are given above.
/-- The marked odd partition fibres in equation (6.1) are equivalent for every coefficient. -/
theorem result (n k : ℕ) : Nonempty (Input n k ≃ Output n k) :=
  ⟨exactEquiv n k⟩

def halve {n k : ℕ} : Input n k → Output n k := exactEquiv n k

def double {n k : ℕ} : Output n k → Input n k := (exactEquiv n k).symm

@[simp] theorem double_halve {n k : ℕ} (p : Input n k) : double (halve p) = p :=
  (exactEquiv n k).symm_apply_apply p

@[simp] theorem halve_double {n k : ℕ} (p : Output n k) : halve (double p) = p :=
  (exactEquiv n k).apply_symm_apply p

theorem halve_weight {n k : ℕ} (p : Input n k) :
    2 * pairWeight (halve p).val = weight p.val := by
  rw [(halve p).property.1, p.property.1]

theorem double_weight {n k : ℕ} (p : Output n k) :
    weight (double p).val = 2 * pairWeight p.val := by
  rw [(double p).property.1, p.property.1]

theorem halve_count {n k : ℕ} (p : Input n k) :
    pairCount (halve p).val = divCount p.val :=
  (halve p).property.2.trans p.property.2.symm

theorem double_count {n k : ℕ} (p : Output n k) :
    divCount (double p).val = pairCount p.val :=
  (double p).property.2.trans p.property.2.symm

end

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel (OddSize MarkedRecord markCoordinates)
open scoped BigOperators

noncomputable section

/-- Appendix A uses an optional record of the multiplicity and the one-based
position of the designated copy. This is the same data at each odd size. -/
def paperPart : Part ≃ Option MarkedRecord where
  toFun
    | .absent => none
    | .marked a b => some (markCoordinates (a, b))
  invFun
    | none => .absent
    | some m => .marked (markCoordinates.symm m).1 (markCoordinates.symm m).2
  left_inv := by
    intro x
    cases x with
    | absent => rfl
    | marked a b =>
      change Part.marked (markCoordinates.symm (markCoordinates (a, b))).1
        (markCoordinates.symm (markCoordinates (a, b))).2 = _
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some m =>
      change some (markCoordinates (markCoordinates.symm m)) = some m
      rw [Equiv.apply_symm_apply]

theorem paperPart_multiplicity (x : Part) :
    ((paperPart x).map fun m => m.val.1).getD 0 = x.multiplicity := by
  cases x <;> rfl

@[simp] private theorem weight_zero : weight (0 : PDO) = 0 := by simp [weight]

private theorem divCount_eq_zero {p : PDO} : divCount p = 0 ↔ p = 0 :=
  Finset.card_eq_zero.trans Finsupp.support_eq_empty

def emptyInput : Input 0 0 := ⟨0, by simp, by simp⟩

def emptyOutput : Output 0 0 :=
  ⟨(0, 0), by simp [pairWeight], by simp [pairCount]⟩

instance : Unique (Input 0 0) :=
  ⟨⟨emptyInput⟩, fun p => Subtype.ext (divCount_eq_zero.mp p.property.2)⟩

instance : Unique (Output 0 0) where
  default := emptyOutput
  uniq p := by
    apply Subtype.ext
    have h := Nat.add_eq_zero_iff.mp p.property.2
    exact Prod.ext (divCount_eq_zero.mp h.1) (divCount_eq_zero.mp h.2)

@[simp] theorem halve_empty : halve emptyInput = emptyOutput := Subsingleton.elim _ _
@[simp] theorem double_empty : double emptyOutput = emptyInput := Subsingleton.elim _ _

private theorem sum_firstOdds (r : ℕ) :
    (∑ i : Fin r, (2 * i.val + 1)) = r * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin r, (2 * i.val + 1)) + (2 * r + 1) = (r + 1) * (r + 1)
    rw [ih]
    ring

private theorem orderedSize_ge (p : PDO) (i : Fin (divCount p)) :
    2 * i.val + 1 ≤ (orderedSizes p i).val.val := by
  let e := p.support.orderIsoOfFin (k := divCount p) rfl
  change 2 * i.val + 1 ≤ (e i).val.val
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have ho := (e ⟨0, hm⟩).val.property
    change 1 ≤ (e ⟨0, hm⟩).val.val
    omega
  | succ m ih =>
    have hm' : m < divCount p := Nat.lt_of_succ_lt hm
    have hlt : (e ⟨m, hm'⟩).val.val < (e ⟨m+1, hm⟩).val.val :=
      e.strictMono (show (⟨m, hm'⟩ : Fin (divCount p)) < ⟨m+1, hm⟩ from Nat.lt_succ_self m)
    have h₁ := (e ⟨m, hm'⟩).val.property
    have h₂ := (e ⟨m+1, hm⟩).val.property
    have hle := ih hm'
    change 2 * m + 1 ≤ (e ⟨m, hm'⟩).val.val at hle
    change 2 * (m + 1) + 1 ≤ (e ⟨m + 1, hm⟩).val.val
    omega

private theorem divCount_sq_le_weight (p : PDO) : divCount p * divCount p ≤ weight p := by
  rw [← sum_firstOdds]
  calc
    _ ≤ ∑ i : Fin (divCount p), (orderedSizes p i).val.val := Finset.sum_le_sum
      (fun i _ => orderedSize_ge p i)
    _ = ∑ d ∈ p.support, d.val :=
      ((orderedSizes p).sum_comp (fun d => d.val.val)).trans (Finset.sum_coe_sort _ _)
    _ ≤ weight p := Finset.sum_le_sum fun d hd => by
      have hn := Finsupp.mem_support_iff.mp hd
      cases h : p d with
      | absent => exact (hn h).elim
      | marked a b => exact Nat.le_mul_of_pos_right _ (by simp [Part.multiplicity])

private def firstOdd (r : ℕ) : Fin r ↪ OddSize where
  toFun i := ⟨2 * i.val + 1, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hval := congrArg Subtype.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at hval
    omega

private def firstOdds (r extra : ℕ) : PDO :=
  let sizes := Finset.univ.map (firstOdd r)
  ⟨sizes, fun d =>
    if d ∈ sizes then Part.marked (if d.val = 1 then extra else 0) 0 else 0,
    fun d => by
      by_cases h : d ∈ sizes
      · simp only [h, ite_true, true_iff]
        change Part.marked _ 0 ≠ Part.absent
        simp
      · simp [h]⟩

private theorem firstOdds_count (r extra : ℕ) : divCount (firstOdds r extra) = r := by
  change (Finset.univ.map (firstOdd r)).card = r
  simp

private theorem firstOdds_weight (r extra : ℕ) (hr : 0 < r) :
    weight (firstOdds r extra) = r * r + extra := by
  unfold weight
  change (∑ d ∈ Finset.univ.map (firstOdd r), _) = _
  rw [Finset.sum_map]
  let z : Fin r := ⟨0, hr⟩
  calc
    _ = ∑ i : Fin r, (2 * i.val + 1 + if i = z then extra else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : firstOdd r i ∈ Finset.univ.map (firstOdd r) :=
        Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      change (2 * i.val + 1) *
        (if firstOdd r i ∈ Finset.univ.map (firstOdd r) then
          Part.marked (if 2 * i.val + 1 = 1 then extra else 0) 0 else 0).multiplicity = _
      rw [ite_eq_left hi]
      by_cases h : i = z
      · subst i
        simp [z, Part.multiplicity, Nat.add_comm]
      · have hi0 : i.val ≠ 0 := fun he => h (Fin.ext he)
        simp [hi0, h, Part.multiplicity]
    _ = r * r + extra := by
      rw [Finset.sum_add_distrib, sum_firstOdds]
      simp

private def lightest (r : ℕ) : PDO := firstOdds r 0

private theorem lightest_weight (r : ℕ) : weight (lightest r) = r * r := by
  cases r with
  | zero =>
    have h : lightest 0 = 0 := divCount_eq_zero.mp (firstOdds_count 0 0)
    simp [h]
  | succ r => simpa [lightest] using firstOdds_weight (r + 1) 0 (Nat.succ_pos r)

private theorem output_nonempty_of_split {n k i j : ℕ}
    (hk : 0 < k) (hs : i + j = k) (hw : i * i + j * j ≤ n) : Nonempty (Output n k) := by
  let extra := n - (i * i + j * j)
  by_cases hi : 0 < i
  · refine ⟨⟨(firstOdds i extra, lightest j), ?_, ?_⟩⟩
    · change weight (firstOdds i extra) + weight (lightest j) = n
      rw [firstOdds_weight i extra hi, lightest_weight]
      omega
    · change divCount (firstOdds i extra) + divCount (firstOdds j 0) = k
      rwa [firstOdds_count, firstOdds_count]
  · have hj : 0 < j := by omega
    refine ⟨⟨(lightest i, firstOdds j extra), ?_, ?_⟩⟩
    · change weight (lightest i) + weight (firstOdds j extra) = n
      rw [lightest_weight, firstOdds_weight j extra hj]
      omega
    · change divCount (firstOdds i 0) + divCount (firstOdds j extra) = k
      rwa [firstOdds_count, firstOdds_count]

private theorem split_of_square_le {n k : ℕ} (h : k * k ≤ 2 * n) :
    ∃ i j : ℕ, i + j = k ∧ i * i + j * j ≤ n := by
  let t := k / 2
  by_cases he : k % 2 = 0
  · have hk : k = 2 * t := by dsimp [t]; omega
    refine ⟨t, t, by omega, ?_⟩
    rw [hk] at h
    nlinarith only [h]
  · have hk : k = 2 * t + 1 := by dsimp [t]; omega
    refine ⟨t, t + 1, by omega, ?_⟩
    rw [hk] at h
    have hl : 2 * (t * t + (t + 1) * (t + 1)) ≤ 2 * n + 1 := by nlinarith only [h]
    omega

/-- The two coefficient families are inhabited at `(0,0)`, and for positive
`k` exactly when the least possible aggregate weight is at most `n`. -/
theorem output_nonempty_iff (n k : ℕ) :
    Nonempty (Output n k) ↔ (n = 0 ∧ k = 0) ∨ (0 < k ∧ k * k ≤ 2 * n) := by
  constructor
  · rintro ⟨p⟩
    by_cases hk : k = 0
    · left
      have hc := Nat.add_eq_zero_iff.mp (p.property.2.trans hk)
      have h₀ := divCount_eq_zero.mp hc.1
      have h₁ := divCount_eq_zero.mp hc.2
      have hw : weight p.val.1 + weight p.val.2 = n := p.property.1
      simp [h₀, h₁] at hw
      exact ⟨hw.symm, hk⟩
    · right
      have hc : divCount p.val.1 + divCount p.val.2 = k := p.property.2
      have hw : weight p.val.1 + weight p.val.2 = n := p.property.1
      refine ⟨Nat.pos_of_ne_zero hk, ?_⟩
      have h₀ := divCount_sq_le_weight p.val.1
      have h₁ := divCount_sq_le_weight p.val.2
      have hsq := sq_nonneg ((divCount p.val.1 : ℤ) - (divCount p.val.2 : ℤ))
      have hi : ((divCount p.val.1 + divCount p.val.2 : ℕ) : ℤ) *
          ((divCount p.val.1 + divCount p.val.2 : ℕ) : ℤ) ≤
            (2 : ℤ) * ((weight p.val.1 + weight p.val.2 : ℕ) : ℤ) := by
        have h₀' : (divCount p.val.1 : ℤ) * divCount p.val.1 ≤ weight p.val.1 := by exact_mod_cast h₀
        have h₁' : (divCount p.val.2 : ℤ) * divCount p.val.2 ≤ weight p.val.2 := by exact_mod_cast h₁
        push_cast
        nlinarith only [h₀', h₁', hsq]
      have hnat : (divCount p.val.1 + divCount p.val.2) *
          (divCount p.val.1 + divCount p.val.2) ≤ 2 * (weight p.val.1 + weight p.val.2) := by
        exact_mod_cast hi
      simpa only [hc, hw] using hnat
  · rintro (⟨rfl, rfl⟩ | ⟨hk, hw⟩)
    · exact ⟨emptyOutput⟩
    · obtain ⟨i, j, hs, hw⟩ := split_of_square_le hw
      exact output_nonempty_of_split hk hs hw

end

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers
