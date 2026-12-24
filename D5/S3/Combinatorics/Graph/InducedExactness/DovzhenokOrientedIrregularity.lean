/- GID: D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.Digraph.Basic, mathlib/module/Mathlib.Order.RelIso.Basic]
   utility: none
   digest: Induced-copy irregularity for every consistently directed path and cycle of order at least three. -/

import D5.S3.Combinatorics.Graph.InducedExactness.LayeredOrientedIncidence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact witnesses for induced oriented irregularity

Finite boundary witnesses and the uniform two-vertex layer construction.
The incidence equivalence identifies the actual induced-copy count with the
number of valid selections through a fixed vertex.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity

open Function
open scoped BigOperators

section Layers

variable {n : ℕ} {w : Fin n → ℕ}

private theorem copyDegree_eq_transversal (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (i : Fin n) (a : Fin (w i)) :
    copyDegree (pattern hn cycle) (host hn M cycle) ⟨i, a⟩ =
      Nat.card {x : Transversal M // x.val i = a} :=
  Nat.card_congr (incidentEquiv hn M cycle i a).symm

/-! ## Splitting a transversal at a fixed vertex -/

/-- A valid selection on an interval of layers with upper endpoint i fixed at a. -/
private def Prefix (M : Transition w) (i : Fin n) (a : Fin (w i)) :=
  {x : (j : {j : Fin n // j ≤ i}) → Fin (w j.val) //
    x ⟨i, le_rfl⟩ = a ∧
      ∀ (j k : {j : Fin n // j ≤ i}) (h : j.val.val + 1 = k.val.val),
        M j.val k.val h (x j) (x k) = true}

/-- A valid selection on an interval of layers with lower endpoint i fixed at a. -/
private def Suffix (M : Transition w) (i : Fin n) (a : Fin (w i)) :=
  {x : (j : {j : Fin n // i ≤ j}) → Fin (w j.val) //
    x ⟨i, le_rfl⟩ = a ∧
      ∀ (j k : {j : Fin n // i ≤ j}) (h : j.val.val + 1 = k.val.val),
        M j.val k.val h (x j) (x k) = true}

private noncomputable def prefixCount (M : Transition w) (i : Fin n) (a : Fin (w i)) : ℕ :=
  Nat.card (Prefix M i a)

private noncomputable def suffixCount (M : Transition w) (i : Fin n) (a : Fin (w i)) : ℕ :=
  Nat.card (Suffix M i a)

private def restrictAt (M : Transition w) (i : Fin n) (a : Fin (w i))
    (x : {x : Transversal M // x.val i = a}) : Prefix M i a × Suffix M i a :=
  (⟨fun j => x.val.val j.val, x.property, fun j k h => x.val.property j.val k.val h⟩,
   ⟨fun j => x.val.val j.val, x.property, fun j k h => x.val.property j.val k.val h⟩)

/-- Restriction to the two intervals gives independent choices with the shared
endpoint fixed. Every pair of choices glues to a unique full transversal. -/
private noncomputable def prefixSuffixEquiv (M : Transition w) (i : Fin n) (a : Fin (w i)) :
    {x : Transversal M // x.val i = a} ≃ Prefix M i a × Suffix M i a := by
  classical
  apply Equiv.ofBijective (restrictAt M i a)
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases hj : j ≤ i
    · exact congrFun (congrArg (fun r : Prefix M i a × Suffix M i a => r.1.val) h) ⟨j, hj⟩
    · exact congrFun (congrArg (fun r : Prefix M i a × Suffix M i a => r.2.val) h)
        ⟨j, le_of_lt (lt_of_not_ge hj)⟩
  · rintro ⟨p, s⟩
    let x (j : Fin n) : Fin (w j) :=
      if hj : j ≤ i then p.val ⟨j, hj⟩ else s.val ⟨j, le_of_lt (lt_of_not_ge hj)⟩
    have left (j : Fin n) (hj : j ≤ i) : x j = p.val ⟨j, hj⟩ := dite_eq_left hj
    have right (j : Fin n) (hj : i ≤ j) : x j = s.val ⟨j, hj⟩ := by
      by_cases hj' : j ≤ i
      · have he : j = i := le_antisymm hj' hj
        subst j
        rw [left i le_rfl, p.property.1, s.property.1]
      · exact dite_eq_right hj'
    have valid (j k : Fin n) (h : j.val + 1 = k.val) :
        M j k h (x j) (x k) = true := by
      by_cases hk : k ≤ i
      · have hj : j ≤ i := by omega
        rw [left j hj, left k hk]
        exact p.property.2 ⟨j, hj⟩ ⟨k, hk⟩ h
      · have hj : i ≤ j := by omega
        have hk' : i ≤ k := by omega
        rw [right j hj, right k hk']
        exact s.property.2 ⟨j, hj⟩ ⟨k, hk'⟩ h
    refine ⟨⟨⟨x, valid⟩, (left i le_rfl).trans p.property.1⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext j
      exact left j.val j.property
    · apply Subtype.ext
      funext j
      exact right j.val j.property

/-- The actual induced-copy degree equals the product of the two partial counts. -/
private theorem copyDegree_eq_prefix_mul_suffix (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (i : Fin n) (a : Fin (w i)) :
    copyDegree (pattern hn cycle) (host hn M cycle) ⟨i, a⟩ =
      prefixCount M i a * suffixCount M i a := by
  rw [copyDegree_eq_transversal, Nat.card_congr (prefixSuffixEquiv M i a), Nat.card_prod]
  rfl

/-- Natural 0/1 matrix associated with a Boolean transition. -/
private def transitionMatrix (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val) :
    Matrix (Fin (w i)) (Fin (w j)) ℕ :=
  fun a b => if M i j h a b = true then 1 else 0

/-! ## Boundary counts and adjacent-layer recurrences -/

private instance (M : Transition w) (i : Fin n) (a : Fin (w i)) : Finite (Prefix M i a) := by
  unfold Prefix
  infer_instance

private instance (M : Transition w) (i : Fin n) (a : Fin (w i)) : Finite (Suffix M i a) := by
  unfold Suffix
  infer_instance

private theorem prefixCount_first (M : Transition w) (i : Fin n) (hi : i.val = 0)
    (a : Fin (w i)) : prefixCount M i a = 1 := by
  have same (j : {j : Fin n // j ≤ i}) : j.val = i := by
    apply Fin.ext
    have := j.property
    omega
  let x (j : {j : Fin n // j ≤ i}) : Fin (w j.val) :=
    cast (congrArg (fun k => Fin (w k)) (same j).symm) a
  have endpoint : x ⟨i, le_rfl⟩ = a := rfl
  have valid (j k : {j : Fin n // j ≤ i}) (h : j.val.val + 1 = k.val.val) :
      M j.val k.val h (x j) (x k) = true := by
    rw [same j, same k] at h
    omega
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨x, endpoint, valid⟩, fun y => ?_⟩
  apply Subtype.ext
  funext j
  have hj : j = ⟨i, le_rfl⟩ := Subtype.ext (same j)
  subst j
  exact y.property.1

private theorem suffixCount_last (M : Transition w) (i : Fin n) (hi : i.val + 1 = n)
    (a : Fin (w i)) : suffixCount M i a = 1 := by
  have same (j : {j : Fin n // i ≤ j}) : j.val = i := by
    apply Fin.ext
    have := j.property
    have := j.val.isLt
    omega
  let x (j : {j : Fin n // i ≤ j}) : Fin (w j.val) :=
    cast (congrArg (fun k => Fin (w k)) (same j).symm) a
  have endpoint : x ⟨i, le_rfl⟩ = a := rfl
  have valid (j k : {j : Fin n // i ≤ j}) (h : j.val.val + 1 = k.val.val) :
      M j.val k.val h (x j) (x k) = true := by
    rw [same j, same k] at h
    omega
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨x, endpoint, valid⟩, fun y => ?_⟩
  apply Subtype.ext
  funext j
  have hj : j = ⟨i, le_rfl⟩ := Subtype.ext (same j)
  subst j
  exact y.property.1

/-- The disjoint choices of previous vertex and compatible prefix. -/
private abbrev Previous (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val) (b : Fin (w j)) :=
  Σ a : Fin (w i), {_p : Prefix M i a // M i j h a b = true}

/-- The disjoint choices of next vertex and compatible suffix. -/
private abbrev Next (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val) (a : Fin (w i)) :=
  Σ b : Fin (w j), {_s : Suffix M j b // M i j h a b = true}

private theorem previous_ext (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (b : Fin (w j)) (p q : Previous M i j h b)
    (he : p.2.val.val = q.2.val.val) : p = q := by
  rcases p with ⟨a, ⟨⟨p, hp⟩, hp'⟩⟩
  rcases q with ⟨a', ⟨⟨q, hq⟩, hq'⟩⟩
  change p = q at he
  subst q
  have ha : a = a' := hp.1.symm.trans hq.1
  subst a'
  rfl

private theorem next_ext (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (a : Fin (w i)) (p q : Next M i j h a)
    (he : p.2.val.val = q.2.val.val) : p = q := by
  rcases p with ⟨b, ⟨⟨p, hp⟩, hp'⟩⟩
  rcases q with ⟨b', ⟨⟨q, hq⟩, hq'⟩⟩
  change p = q at he
  subst q
  have hb : b = b' := hp.1.symm.trans hq.1
  subst b'
  rfl

private def restrictPrefix (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (b : Fin (w j)) (p : Prefix M j b) : Previous M i j h b := by
  have hij : i ≤ j := by omega
  let x (k : {k : Fin n // k ≤ i}) : Fin (w k.val) :=
    p.val ⟨k.val, k.property.trans hij⟩
  refine ⟨x ⟨i, le_rfl⟩, ⟨⟨x, rfl, ?_⟩, ?_⟩⟩
  · intro k l hkl
    exact p.property.2 ⟨k.val, k.property.trans hij⟩ ⟨l.val, l.property.trans hij⟩ hkl
  · dsimp [x]
    calc
      M i j h (p.val ⟨i, hij⟩) b =
          M i j h (p.val ⟨i, hij⟩) (p.val ⟨j, le_rfl⟩) :=
        congrArg (M i j h (p.val ⟨i, hij⟩)) p.property.1.symm
      _ = true := p.property.2 ⟨i, hij⟩ ⟨j, le_rfl⟩ h

private def restrictSuffix (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (a : Fin (w i)) (s : Suffix M i a) : Next M i j h a := by
  have hij : i ≤ j := by omega
  let x (k : {k : Fin n // j ≤ k}) : Fin (w k.val) :=
    s.val ⟨k.val, hij.trans k.property⟩
  refine ⟨x ⟨j, le_rfl⟩, ⟨⟨x, rfl, ?_⟩, ?_⟩⟩
  · intro k l hkl
    exact s.property.2 ⟨k.val, hij.trans k.property⟩ ⟨l.val, hij.trans l.property⟩ hkl
  · dsimp [x]
    calc
      M i j h a (s.val ⟨j, hij⟩) =
          M i j h (s.val ⟨i, le_rfl⟩) (s.val ⟨j, hij⟩) :=
        congrArg (fun c => M i j h c (s.val ⟨j, hij⟩)) s.property.1.symm
      _ = true := s.property.2 ⟨i, le_rfl⟩ ⟨j, hij⟩ h

/-- A prefix ending in layer j uniquely restricts to the previous prefix. -/
private noncomputable def prefixStepEquiv (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (b : Fin (w j)) : Prefix M j b ≃ Previous M i j h b := by
  have hij : i ≤ j := by omega
  apply Equiv.ofBijective (restrictPrefix M i j h b)
  constructor
  · intro p q he
    apply Subtype.ext
    funext k
    by_cases hk : k.val ≤ i
    · exact congrArg (fun r : Previous M i j h b => r.2.val.val ⟨k.val, hk⟩) he
    · have hkj : k.val = j := by
        apply Fin.ext
        have := k.property
        omega
      have hk' : k = ⟨j, le_rfl⟩ := Subtype.ext hkj
      subst k
      exact p.property.1.trans q.property.1.symm
  · rintro ⟨a, p, hp⟩
    have onlyLast (k : {k : Fin n // k ≤ j}) (hk : ¬ k.val ≤ i) : j = k.val := by
      apply Fin.ext
      have := k.property
      omega
    let x (k : {k : Fin n // k ≤ j}) : Fin (w k.val) :=
      if hk : k.val ≤ i then p.val ⟨k.val, hk⟩
      else cast (congrArg (fun l => Fin (w l)) (onlyLast k hk)) b
    have left (k : {k : Fin n // k ≤ j}) (hk : k.val ≤ i) :
        x k = p.val ⟨k.val, hk⟩ := dite_eq_left hk
    have atLast : x ⟨j, le_rfl⟩ = b := by
      dsimp [x]
      rw [dite_eq_right (by omega)]
    have valid (k l : {k : Fin n // k ≤ j}) (hkl : k.val.val + 1 = l.val.val) :
        M k.val l.val hkl (x k) (x l) = true := by
      by_cases hl : l.val ≤ i
      · have hk : k.val ≤ i := by omega
        rw [left k hk, left l hl]
        exact p.property.2 ⟨k.val, hk⟩ ⟨l.val, hl⟩ hkl
      · have hl' : l = ⟨j, le_rfl⟩ := Subtype.ext (onlyLast l hl).symm
        subst l
        change k.val.val + 1 = j.val at hkl
        have hk : k.val = i := by apply Fin.ext; omega
        have hk' : k = ⟨i, hij⟩ := Subtype.ext hk
        subst k
        rw [left _ le_rfl, atLast, p.property.1]
        exact hp
    refine ⟨⟨x, atLast, valid⟩, ?_⟩
    apply previous_ext
    funext k
    exact left _ k.property

/-- A suffix beginning in layer i uniquely restricts to the next suffix. -/
private noncomputable def suffixStepEquiv (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val)
    (a : Fin (w i)) : Suffix M i a ≃ Next M i j h a := by
  have hij : i ≤ j := by omega
  apply Equiv.ofBijective (restrictSuffix M i j h a)
  constructor
  · intro p q he
    apply Subtype.ext
    funext k
    by_cases hk : j ≤ k.val
    · exact congrArg (fun r : Next M i j h a => r.2.val.val ⟨k.val, hk⟩) he
    · have hki : k.val = i := by
        apply Fin.ext
        have := k.property
        omega
      have hk' : k = ⟨i, le_rfl⟩ := Subtype.ext hki
      subst k
      exact p.property.1.trans q.property.1.symm
  · rintro ⟨b, s, hs⟩
    have onlyFirst (k : {k : Fin n // i ≤ k}) (hk : ¬ j ≤ k.val) : i = k.val := by
      apply Fin.ext
      have := k.property
      omega
    let x (k : {k : Fin n // i ≤ k}) : Fin (w k.val) :=
      if hk : j ≤ k.val then s.val ⟨k.val, hk⟩
      else cast (congrArg (fun l => Fin (w l)) (onlyFirst k hk)) a
    have right (k : {k : Fin n // i ≤ k}) (hk : j ≤ k.val) :
        x k = s.val ⟨k.val, hk⟩ := dite_eq_left hk
    have atFirst : x ⟨i, le_rfl⟩ = a := by
      dsimp [x]
      rw [dite_eq_right (by omega)]
    have valid (k l : {k : Fin n // i ≤ k}) (hkl : k.val.val + 1 = l.val.val) :
        M k.val l.val hkl (x k) (x l) = true := by
      by_cases hk : j ≤ k.val
      · have hl : j ≤ l.val := by omega
        rw [right k hk, right l hl]
        exact s.property.2 ⟨k.val, hk⟩ ⟨l.val, hl⟩ hkl
      · have hk' : k = ⟨i, le_rfl⟩ := Subtype.ext (onlyFirst k hk).symm
        subst k
        change i.val + 1 = l.val.val at hkl
        have hl : l.val = j := by apply Fin.ext; omega
        have hl' : l = ⟨j, hij⟩ := Subtype.ext hl
        subst l
        rw [atFirst, right _ le_rfl, s.property.1]
        exact hs
    refine ⟨⟨x, atFirst, valid⟩, ?_⟩
    apply next_ext
    funext k
    exact right _ k.property

private theorem card_allowed (A : Type*) (p : Bool) :
    Nat.card {_x : A // p = true} = Nat.card A * (if p = true then 1 else 0) := by
  by_cases h : p = true
  · rw [ite_eq_left h, mul_one]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => h))
  · have : IsEmpty {x : A // p = true} := ⟨fun x => h x.property⟩
    simp [h]

/-- Row-vector multiplication gives the prefix count at the next layer. -/
private theorem prefixCount_step (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val) :
    prefixCount M j = Matrix.vecMul (prefixCount M i) (transitionMatrix M i j h) := by
  funext b
  change Nat.card (Prefix M j b) = ∑ a : Fin (w i),
    Nat.card (Prefix M i a) * transitionMatrix M i j h a b
  rw [Nat.card_congr (prefixStepEquiv M i j h b)]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact card_allowed (Prefix M i a) (M i j h a b)

/-- Column-vector multiplication gives the suffix count at the previous layer. -/
private theorem suffixCount_step (M : Transition w) (i j : Fin n) (h : i.val + 1 = j.val) :
    suffixCount M i = Matrix.mulVec (transitionMatrix M i j h) (suffixCount M j) := by
  funext a
  change Nat.card (Suffix M i a) = ∑ b : Fin (w j),
    transitionMatrix M i j h a b * Nat.card (Suffix M j b)
  rw [Nat.card_congr (suffixStepEquiv M i j h a)]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]
  exact card_allowed (Suffix M j b) (M i j h a b)

end Layers

namespace SmallWitnesses

variable {n : ℕ} {w : Fin n → ℕ}

/-- Test the forward transition at every pair of layers. -/
private def validSelection (M : Transition w) (x : ∀ i : Fin n, Fin (w i)) : Prop :=
  ∀ i j : Fin n, (if h : i.val + 1 = j.val then M i j h (x i) (x j) else true) = true

private instance (M : Transition w) (x : ∀ i : Fin n, Fin (w i)) :
    Decidable (validSelection M x) := by
  unfold validSelection
  infer_instance

private theorem validSelection_iff (M : Transition w) (x : ∀ i : Fin n, Fin (w i)) :
    validSelection M x ↔
      ∀ (i j : Fin n) (h : i.val + 1 = j.val), M i j h (x i) (x j) = true := by
  constructor
  · intro hx i j h
    simpa only [dite_eq_left h] using hx i j
  · intro hx i j
    by_cases h : i.val + 1 = j.val
    · simpa only [dite_eq_left h] using hx i j h
    · simp only [dite_eq_right h]

/-- The computable count enumerates tuples with the specified vertex fixed. -/
private def countAt (M : Transition w) (v : Vertex w) : ℕ :=
  Fintype.card {x : (∀ i : Fin n, Fin (w i)) // validSelection M x ∧ x v.1 = v.2}

private theorem copyDegree_eq_countAt (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (v : Vertex w) : copyDegree (pattern hn cycle) (host hn M cycle) v = countAt M v := by
  obtain ⟨i, a⟩ := v
  rw [copyDegree_eq_transversal]
  let e : {x : Transversal M // x.val i = a} ≃
      {x : (∀ j : Fin n, Fin (w j)) // validSelection M x ∧ x i = a} :=
    { toFun := fun x => ⟨x.val.val, (validSelection_iff M _).2 x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, (validSelection_iff M _).1 x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

private theorem certify (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (degrees : Vertex w → ℕ) (counts : ∀ v, countAt M v = degrees v)
    (positive : ∀ v, 0 < degrees v)
    (distinct : ∀ u v, degrees u = degrees v → u = v) :
    let degree := copyDegree (pattern hn cycle) (host hn M cycle)
    (∀ v, 0 < degree v) ∧ Function.Injective degree := by
  dsimp only
  have h : copyDegree (pattern hn cycle) (host hn M cycle) = degrees :=
    funext fun v => (copyDegree_eq_countAt hn M cycle v).trans (counts v)
  rw [h]
  exact ⟨positive, fun {_ _} => distinct _ _⟩

/-- Read the binary matrix for the transition out of layer i, in row order. -/
private def ofMatrices (matrices : Array (Array (Array Nat))) : Transition w :=
  fun i _ _ a b =>
    let rows := matrices[i.val]?.getD #[]
    let row := rows[a.val]?.getD #[]
    row[b.val]?.getD 0 == 1

private def widths3 (i : Fin 3) : ℕ := #[3, 6, 5][i.val]?.getD 0

private def widths4 (i : Fin 4) : ℕ := #[3, 6, 5, 1][i.val]?.getD 0

private def widths5 (i : Fin 5) : ℕ := #[2, 2, 2, 3, 2][i.val]?.getD 0

private def firstTwoMatrices : Array (Array (Array Nat)) :=
  #[#[#[1, 1, 0, 0, 1, 1],
      #[1, 1, 1, 1, 1, 1],
      #[1, 1, 0, 1, 1, 1]],
    #[#[1, 0, 0, 1, 1],
      #[1, 1, 0, 1, 1],
      #[1, 0, 1, 1, 0],
      #[0, 1, 0, 0, 1],
      #[0, 0, 1, 1, 0],
      #[1, 1, 1, 1, 1]]]

private def transitions3 : Transition widths3 := ofMatrices firstTwoMatrices

private def transitions4 : Transition widths4 :=
  ofMatrices (firstTwoMatrices.push #[#[1], #[1], #[1], #[1], #[1]])

private def transitions5 : Transition widths5 :=
  ofMatrices #[#[#[0, 1], #[1, 1]],
               #[#[0, 1], #[1, 1]],
               #[#[0, 0, 1], #[1, 1, 1]],
               #[#[0, 1], #[1, 1], #[1, 1]]]

private def degreeAt (rows : Array (Array Nat)) (v : Vertex w) : ℕ :=
  (rows[v.1.val]?.getD #[])[v.2.val]?.getD 0

private def firstThreeDegreeRows : Array (Array Nat) :=
  #[#[14, 19, 16], #[9, 12, 3, 4, 6, 15], #[10, 8, 7, 13, 11]]

private def degrees3 : Vertex widths3 → ℕ := degreeAt firstThreeDegreeRows

private def degrees4 : Vertex widths4 → ℕ := degreeAt (firstThreeDegreeRows.push #[49])

private def degrees5 : Vertex widths5 → ℕ :=
  degreeAt #[#[7, 12], #[5, 14], #[4, 15], #[3, 6, 10], #[8, 11]]

set_option maxHeartbeats 1000000 in
private theorem boundary_three (cycle : Bool) :
    let degree := copyDegree (pattern (n := 3) (by decide) cycle)
      (host (by decide) transitions3 cycle)
    Fintype.card (Vertex widths3) = 14 ∧
      (∀ v, 0 < degree v) ∧ Function.Injective degree :=
  ⟨by decide, certify (by decide) transitions3 cycle degrees3
    (by decide) (by decide) (by decide)⟩

set_option maxHeartbeats 1000000 in
private theorem boundary_four (cycle : Bool) :
    let degree := copyDegree (pattern (n := 4) (by decide) cycle)
      (host (by decide) transitions4 cycle)
    Fintype.card (Vertex widths4) = 15 ∧
      (∀ v, 0 < degree v) ∧ Function.Injective degree :=
  ⟨by decide, certify (by decide) transitions4 cycle degrees4
    (by decide) (by decide) (by decide)⟩

set_option maxHeartbeats 1000000 in
private theorem boundary_five (cycle : Bool) :
    let degree := copyDegree (pattern (n := 5) (by decide) cycle)
      (host (by decide) transitions5 cycle)
    Fintype.card (Vertex widths5) = 11 ∧
      (∀ v, 0 < degree v) ∧ Function.Injective degree :=
  ⟨by decide, certify (by decide) transitions5 cycle degrees5
    (by decide) (by decide) (by decide)⟩

end SmallWitnesses

namespace Counts

open scoped BigOperators Matrix

/-- A binary transition matrix between each layer and its successor. -/
private abbrev Transition (w : ℕ → ℕ) :=
  (i : ℕ) → Matrix (Fin (w i)) (Fin (w (i + 1))) Bool

private abbrev Vertex (w : ℕ → ℕ) (m : ℕ) := Σ i : Fin (m + 1), Fin (w i.val)

private abbrev Tuple (w : ℕ → ℕ) (m : ℕ) := (i : Fin (m + 1)) → Fin (w i.val)

private def Valid {w : ℕ → ℕ} {m : ℕ} (M : Transition w) (x : Tuple w m) : Prop :=
  ∀ i : Fin m, M i.val (x i.castSucc) (x i.succ) = true

private instance {w : ℕ → ℕ} {m : ℕ} (M : Transition w) (x : Tuple w m) :
    Decidable (Valid M x) :=
  inferInstanceAs (Decidable (∀ i : Fin m, M i.val (x i.castSucc) (x i.succ) = true))

private abbrev Incident {w : ℕ → ℕ} {m : ℕ} (M : Transition w) (v : Vertex w m) :=
  {x : Tuple w m // Valid M x ∧ x v.1 = v.2}

private def count {w : ℕ → ℕ} {m : ℕ} (M : Transition w) (v : Vertex w m) : ℕ :=
  Fintype.card (Incident M v)

private abbrev tailWidth (w : ℕ → ℕ) : ℕ → ℕ := fun i => w (i + 1)

private abbrev tailMatrix {w : ℕ → ℕ} (M : Transition w) : Transition (tailWidth w) :=
  fun i => M (i + 1)

private def prependEquiv (w : ℕ → ℕ) (m : ℕ) :
    Fin (w 0) × Tuple (tailWidth w) m ≃ Tuple w (m + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    let x : Tuple w (m + 1) := Fin.cons p.1 p.2
    change (x 0, Fin.tail x) = p
    have h₁ : x 0 = p.1 := Fin.cons_zero _ _
    have h₂ : Fin.tail x = p.2 := Fin.tail_cons _ _
    rw [h₁, h₂]
    rfl
  right_inv x := Fin.cons_self_tail x

private theorem valid_cons {w : ℕ → ℕ} {m : ℕ} (M : Transition w)
    (a : Fin (w 0)) (x : Tuple (tailWidth w) m) :
    Valid M (Fin.cons a x) ↔ M 0 a (x 0) = true ∧ Valid (tailMatrix M) x := by
  simp only [Valid, Fin.forall_fin_succ, Fin.castSucc_zero]
  rfl

private def advance {w : ℕ → ℕ} (M : Transition w) (i : ℕ)
    (a : Fin (w i) → ℕ) (y : Fin (w (i + 1))) : ℕ :=
  ∑ x, if M i x y then a x else 0

private def weightedPrefix {w : ℕ → ℕ} (M : Transition w) (a : Fin (w 0) → ℕ) :
    (i : ℕ) → Fin (w i) → ℕ
  | 0 => a
  | i + 1 => advance M i (weightedPrefix M a i)

/-- The forward recurrence starts with one way to choose each first-layer vertex. -/
private def prefixCount {w : ℕ → ℕ} (M : Transition w) (i : ℕ) (x : Fin (w i)) : ℕ :=
  weightedPrefix M (fun _ => 1) i x

private theorem prefix_zero {w : ℕ → ℕ} (M : Transition w) (x : Fin (w 0)) :
    prefixCount M 0 x = 1 := rfl

private theorem prefix_succ {w : ℕ → ℕ} (M : Transition w) (i : ℕ) (y : Fin (w (i + 1))) :
    prefixCount M (i + 1) y = ∑ x, if M i x y then prefixCount M i x else 0 := rfl

/-- The backward recurrence counts completions over `d` transitions starting at layer `i`. -/
private def suffix {w : ℕ → ℕ} (M : Transition w) : ℕ → (i : ℕ) → Fin (w i) → ℕ
  | 0, _, _ => 1
  | d + 1, i, x => ∑ y, if M i x y then suffix M d (i + 1) y else 0

private theorem suffix_zero {w : ℕ → ℕ} (M : Transition w) (i : ℕ) (x : Fin (w i)) :
    suffix M 0 i x = 1 := rfl

private theorem suffix_succ {w : ℕ → ℕ} (M : Transition w) (d i : ℕ) (x : Fin (w i)) :
    suffix M (d + 1) i x = ∑ y, if M i x y then suffix M d (i + 1) y else 0 := rfl

private theorem weightedPrefix_tail {w : ℕ → ℕ} (M : Transition w)
    (a : Fin (w 0) → ℕ) (i : ℕ) :
    weightedPrefix (tailMatrix M) (advance M 0 a) i = weightedPrefix M a (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change advance (tailMatrix M) i (weightedPrefix (tailMatrix M) (advance M 0 a) i) =
      advance M (i + 1) (weightedPrefix M a (i + 1))
    rw [ih]
    rfl

private theorem suffix_tail {w : ℕ → ℕ} (M : Transition w)
    (d i : ℕ) (x : Fin (w (i + 1))) :
    suffix (tailMatrix M) d i x = suffix M d (i + 1) x := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [suffix_succ, ih]

private theorem sum_cons {w : ℕ → ℕ} {m : ℕ} (M : Transition w)
    (a : Fin (w 0) → ℕ) (P : Tuple (tailWidth w) m → Prop) [DecidablePred P] :
    (∑ x : Tuple w (m + 1), if Valid M x ∧ P (Fin.tail x) then a (x 0) else 0) =
      ∑ y : Tuple (tailWidth w) m,
        if Valid (tailMatrix M) y ∧ P y then advance M 0 a (y 0) else 0 := by
  rw [← (prependEquiv w m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  let z (x : Fin (w 0)) : Tuple w (m + 1) := Fin.cons x y
  change (∑ x, if Valid M (z x) ∧ P (Fin.tail (z x)) then a (z x 0) else 0) = _
  have h₁ (x : Fin (w 0)) : z x 0 = x := Fin.cons_zero _ _
  have h₂ (x : Fin (w 0)) : Fin.tail (z x) = y := Fin.tail_cons _ _
  have hv (x : Fin (w 0)) : Valid M (z x) ↔ M 0 x (y 0) = true ∧ Valid (tailMatrix M) y :=
    valid_cons M x y
  simp only [hv, h₁, h₂]
  by_cases hy : Valid (tailMatrix M) y <;> by_cases hp : P y <;> simp [hy, hp, advance]

private theorem sum_valid_eq_sum_suffix {w : ℕ → ℕ} (M : Transition w) (m : ℕ)
    (a : Fin (w 0) → ℕ) :
    (∑ x : Tuple w m, if Valid M x then a (x 0) else 0) =
      ∑ z, a z * suffix M m 0 z := by
  induction m generalizing w with
  | zero =>
    let e : Tuple w 0 ≃ Fin (w 0) :=
      { toFun := fun x => x 0
        invFun := fun a i => (Fin.eq_zero i).symm ▸ a
        left_inv := fun x => by funext i; obtain rfl := Fin.eq_zero i; rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ (fun x => by simp [e, Valid, suffix_zero])
  | succ m ih =>
    calc
      _ = ∑ y : Tuple (tailWidth w) m,
          if Valid (tailMatrix M) y then advance M 0 a (y 0) else 0 := by
        simpa only [and_true] using sum_cons M a (fun _ => True)
      _ = ∑ y, advance M 0 a y * suffix M m 1 y := by
        simp only [ih, suffix_tail M m 0]
      _ = _ := by
        simp only [advance, suffix_succ, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        split <;> simp_all

private theorem sum_incident_head {w : ℕ → ℕ} (M : Transition w) (m : ℕ)
    (a : Fin (w 0) → ℕ) (j : Fin (w 0)) :
    (∑ x : Tuple w m, if @Valid w m M x then
      (if (x 0).val = j.val then a (x 0) else 0) else 0) =
      a j * suffix M m 0 j := by
  calc
    _ = ∑ z : Fin (w 0), (if z.val = j.val then a z else 0) * suffix M m 0 z :=
      sum_valid_eq_sum_suffix M m (fun z : Fin (w 0) => if z.val = j.val then a z else 0)
    _ = _ := by simp [Fin.val_inj]

private theorem sum_incident_eq {w : ℕ → ℕ} (M : Transition w) {m : ℕ}
    (a : Fin (w 0) → ℕ) (i : Fin (m + 1)) (j : Fin (w i.val)) :
    (∑ x : Tuple w m, if Valid M x ∧ (x i).val = j.val then a (x 0) else 0) =
      weightedPrefix M a i.val j * suffix M (m - i.val) i.val j := by
  induction m generalizing w with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simpa only [← ite_and, Fin.val_zero, Nat.sub_zero, weightedPrefix] using
      sum_incident_head M 0 a j
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) i j
    · intro j
      simpa only [← ite_and, Fin.val_zero, Nat.sub_zero, weightedPrefix] using
        sum_incident_head M (m + 1) a j
    · intro j
      change (∑ x : Tuple w (m + 1), if Valid M x ∧ (Fin.tail x i).val = j.val then a (x 0) else 0) = _
      rw [sum_cons M a (fun y => (y i).val = j.val), ih, weightedPrefix_tail, suffix_tail]
      congr 1
      simp

/-- The count of admissible transversals through a vertex is its prefix count times its suffix. -/
private theorem count_eq_prefix_mul_suffix {w : ℕ → ℕ} (M : Transition w) {m : ℕ}
    (i : Fin (m + 1)) (j : Fin (w i.val)) :
    count M ⟨i, j⟩ = prefixCount M i.val j * suffix M (m - i.val) i.val j := by
  rw [count, Fintype.card_subtype]
  have h := sum_incident_eq M (fun _ => 1) i j
  simp only [Fin.val_inj, Finset.sum_boole, Nat.cast_id] at h
  exact h

/-! ## Two vertices per layer -/

private abbrev widthTwo : ℕ → ℕ := fun _ => 2

private def U : Matrix (Fin 2) (Fin 2) Bool := !![true, true; false, true]

private def L : Matrix (Fin 2) (Fin 2) Bool := !![true, false; true, true]

/-- On indices `0, …, k + 3` these are the transitions `U, L, U^k, L, L`. -/
private def uniform (k : ℕ) : Transition widthTwo :=
  fun i => if i = 1 ∨ k + 2 ≤ i then L else U

private theorem uniform_first (k : ℕ) : uniform k 0 = U := by simp [uniform]

private theorem uniform_second (k : ℕ) : uniform k 1 = L := by simp [uniform]

private theorem uniform_middle (k i : ℕ) (hi : i < k) : uniform k (2 + i) = U := by
  have h₁ : 2 + i ≠ 1 := by omega
  have h₂ : ¬ k + 2 ≤ 2 + i := by omega
  simp [uniform, h₁, h₂]

private theorem uniform_last (k i : ℕ) (hi : k + 2 ≤ i) : uniform k i = L := by
  simp [uniform, hi]

private theorem prefix_U {M : Transition widthTwo} {i : ℕ} (h : M i = U) :
    prefixCount M (i + 1) =
      ![prefixCount M i 0, prefixCount M i 0 + prefixCount M i 1] := by
  funext j
  fin_cases j <;> simp [prefix_succ, h, U, Fin.sum_univ_two]

private theorem prefix_L {M : Transition widthTwo} {i : ℕ} (h : M i = L) :
    prefixCount M (i + 1) =
      ![prefixCount M i 0 + prefixCount M i 1, prefixCount M i 1] := by
  funext j
  fin_cases j <;> simp [prefix_succ, h, L, Fin.sum_univ_two]

private theorem suffix_U {M : Transition widthTwo} {i : ℕ} (h : M i = U) (d : ℕ) :
    suffix M (d + 1) i =
      ![suffix M d (i + 1) 0 + suffix M d (i + 1) 1, suffix M d (i + 1) 1] := by
  funext j
  fin_cases j <;> simp [suffix_succ, h, U, Fin.sum_univ_two]

private theorem suffix_L {M : Transition widthTwo} {i : ℕ} (h : M i = L) (d : ℕ) :
    suffix M (d + 1) i =
      ![suffix M d (i + 1) 0, suffix M d (i + 1) 0 + suffix M d (i + 1) 1] := by
  funext j
  fin_cases j <;> simp [suffix_succ, h, L, Fin.sum_univ_two]

private theorem uniform_prefix_first (k : ℕ) : prefixCount (uniform k) 0 = ![1, 1] := by
  funext j
  fin_cases j <;> rfl

private theorem uniform_prefix_second (k : ℕ) : prefixCount (uniform k) 1 = ![1, 2] := by
  rw [prefix_U (uniform_first k), uniform_prefix_first]
  rfl

private theorem uniform_prefix_middle (k i : ℕ) (hi : i ≤ k) :
    prefixCount (uniform k) (2 + i) = ![3, 3 * i + 2] := by
  induction i with
  | zero => rw [prefix_L (uniform_second k), uniform_prefix_second]; rfl
  | succ i ih =>
    rw [show 2 + (i + 1) = (2 + i) + 1 from rfl, prefix_U (uniform_middle k i (by omega)),
      ih (by omega)]
    congr 1
    simp
    omega

private theorem uniform_prefix_penultimate (k : ℕ) :
    prefixCount (uniform k) (k + 3) = ![3 * k + 5, 3 * k + 2] := by
  rw [prefix_L (uniform_last k (k + 2) (by omega)),
    show k + 2 = 2 + k by omega, uniform_prefix_middle k k le_rfl]
  congr 1
  simp
  omega

private theorem uniform_prefix_last (k : ℕ) :
    prefixCount (uniform k) (k + 4) = ![6 * k + 7, 3 * k + 2] := by
  rw [prefix_L (uniform_last k (k + 3) (by omega)), uniform_prefix_penultimate]
  congr 1
  simp
  omega

private theorem uniform_suffix_last (k : ℕ) : suffix (uniform k) 0 (k + 4) = ![1, 1] := by
  funext j
  fin_cases j <;> rfl

private theorem uniform_suffix_penultimate (k : ℕ) : suffix (uniform k) 1 (k + 3) = ![1, 2] := by
  rw [suffix_L (uniform_last k (k + 3) (by omega)) 0, uniform_suffix_last]
  rfl

private theorem uniform_suffix_middle_add (k t i : ℕ) (h : i + t = k) :
    suffix (uniform k) (t + 2) (2 + i) = ![1 + 3 * t, 3] := by
  induction t generalizing i with
  | zero =>
    have hi : 2 + i = k + 2 := by omega
    rw [hi, suffix_L (uniform_last k (k + 2) (by omega)) 1, uniform_suffix_penultimate]
    rfl
  | succ t ih =>
    change suffix (uniform k) ((t + 2) + 1) (2 + i) = _
    rw [suffix_U (uniform_middle k i (by omega)) (t + 2),
      show 2 + i + 1 = 2 + (i + 1) from rfl, ih (i + 1) (by omega)]
    congr 1

private theorem uniform_suffix_middle (k i : ℕ) (hi : i ≤ k) :
    suffix (uniform k) (k - i + 2) (2 + i) = ![1 + 3 * (k - i), 3] :=
  uniform_suffix_middle_add k (k - i) i (by omega)

private theorem uniform_suffix_second (k : ℕ) :
    suffix (uniform k) (k + 3) 1 = ![3 * k + 1, 3 * k + 4] := by
  rw [suffix_L (uniform_second k) (k + 2)]
  have h := uniform_suffix_middle_add k k 0 (by omega)
  rw [h]
  funext j
  fin_cases j <;> simp <;> omega

private theorem uniform_suffix_first (k : ℕ) :
    suffix (uniform k) (k + 4) 0 = ![6 * k + 5, 3 * k + 4] := by
  rw [suffix_U (uniform_first k) (k + 3), uniform_suffix_second]
  congr 1
  simp
  omega

/-- The degree table at zero-based layer `i`. The middle block starts at layer 2. -/
private def uniformDegrees (k i : ℕ) : Fin 2 → ℕ :=
  if i = 0 then ![6 * k + 5, 3 * k + 4]
  else if i = 1 then ![3 * k + 1, 6 * k + 8]
  else if i = k + 3 then ![3 * k + 5, 6 * k + 4]
  else if i = k + 4 then ![6 * k + 7, 3 * k + 2]
  else ![9 * (k - (i - 2)) + 3, 9 * (i - 2) + 6]

private theorem uniform_count_eq (k : ℕ) (v : Vertex widthTwo (k + 4)) :
    count (uniform k) v = uniformDegrees k v.1.val v.2 := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  change count (uniform k) ⟨⟨i, hi⟩, j⟩ = uniformDegrees k i j
  rw [count_eq_prefix_mul_suffix]
  change prefixCount (uniform k) i j * suffix (uniform k) (k + 4 - i) i j = _
  by_cases h₀ : i = 0
  · subst i
    rw [Nat.sub_zero, uniform_prefix_first, uniform_suffix_first]
    fin_cases j <;> simp [uniformDegrees]
  by_cases h₁ : i = 1
  · subst i
    rw [show k + 4 - 1 = k + 3 by omega, uniform_prefix_second, uniform_suffix_second]
    fin_cases j <;> simp [uniformDegrees]
    all_goals omega
  by_cases hp : i = k + 3
  · subst i
    rw [show k + 4 - (k + 3) = 1 by omega, uniform_prefix_penultimate, uniform_suffix_penultimate]
    fin_cases j <;> simp [uniformDegrees, show k + 3 ≠ 1 by omega]
    all_goals omega
  by_cases hl : i = k + 4
  · subst i
    rw [Nat.sub_self, uniform_prefix_last, uniform_suffix_last]
    fin_cases j <;> simp [uniformDegrees, show k + 4 ≠ 1 by omega]
  have hi' : i - 2 ≤ k := by omega
  have hprefix := uniform_prefix_middle k (i - 2) hi'
  have hsuffix := uniform_suffix_middle k (i - 2) hi'
  rw [show 2 + (i - 2) = i by omega] at hprefix hsuffix
  rw [show k + 4 - i = k - (i - 2) + 2 by omega, hprefix, hsuffix]
  fin_cases j <;> simp [uniformDegrees, h₀, h₁, hp, hl] <;> omega

private theorem uniform_counts_positive (k : ℕ) (v : Vertex widthTwo (k + 4)) :
    0 < count (uniform k) v := by
  obtain ⟨i, j⟩ := v
  rw [uniform_count_eq]
  change 0 < uniformDegrees k i.val j
  unfold uniformDegrees
  split_ifs <;> fin_cases j <;> simp

private theorem uniform_counts_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (@count widthTwo (k + 4) (uniform k)) := by
  rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ hc
  rw [uniform_count_eq, uniform_count_eq] at hc
  change uniformDegrees k i j = uniformDegrees k i' j' at hc
  have sameVertex (h : i = i') (e : j = j') :
      (⟨⟨i, hi⟩, j⟩ : Vertex widthTwo (k + 4)) = ⟨⟨i', hi'⟩, j'⟩ := by
    subst i'
    subst j'
    rfl
  unfold uniformDegrees at hc
  fin_cases j <;> fin_cases j' <;> split_ifs at hc <;> simp at hc <;>
    first | exact sameVertex (by omega) rfl | omega

private theorem uniform_vertex_card (k : ℕ) :
    Fintype.card (Vertex widthTwo (k + 4)) = 2 * (k + 5) := by
  simp [Vertex, Fintype.card_sigma, Nat.mul_comm]

private abbrev actualWidths (n : ℕ) : Fin n → ℕ := fun _ => 2

/-- Restrict the infinite transition recipe to the consecutive pairs of n layers. -/
private def actualTransition {n : ℕ} (M : Transition widthTwo) :
    DovzhenokOrientedIrregularity.Transition (actualWidths n) :=
  fun i _ _ => M i.val

/-- The computable forward recurrence agrees with the actual prefix cardinalities. -/
private theorem actual_prefix_eq {n : ℕ} (M : Transition widthTwo) (i : Fin n) :
    DovzhenokOrientedIrregularity.prefixCount (actualTransition M) i = prefixCount M i.val := by
  obtain ⟨t, ht⟩ := i
  induction t with
  | zero =>
    funext a
    exact (DovzhenokOrientedIrregularity.prefixCount_first (actualTransition M) ⟨0, ht⟩ rfl a).trans
      (prefix_zero M a).symm
  | succ t ih =>
    have ht' : t < n := by omega
    rw [DovzhenokOrientedIrregularity.prefixCount_step (actualTransition M) ⟨t, ht'⟩ ⟨t + 1, ht⟩ rfl,
      ih ht']
    funext a
    rw [prefix_succ]
    change (∑ b : Fin 2, prefixCount M t b * (if M t b a = true then 1 else 0)) =
      ∑ b : Fin 2, if M t b a then prefixCount M t b else 0
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all

/-- The computable backward recurrence agrees with the actual suffix cardinalities. -/
private theorem actual_suffix_eq {n : ℕ} (M : Transition widthTwo) (d t : ℕ)
    (h : d + t + 1 = n) (ht : t < n) :
    DovzhenokOrientedIrregularity.suffixCount (actualTransition M) ⟨t, ht⟩ = suffix M d t := by
  induction d generalizing t with
  | zero =>
    funext a
    exact (DovzhenokOrientedIrregularity.suffixCount_last (actualTransition M) ⟨t, ht⟩
      (by change t + 1 = n; omega) a).trans (suffix_zero M t a).symm
  | succ d ih =>
    have ht' : t + 1 < n := by omega
    rw [DovzhenokOrientedIrregularity.suffixCount_step (actualTransition M) ⟨t, ht⟩ ⟨t + 1, ht'⟩ rfl,
      ih (t + 1) (by omega) ht']
    funext a
    rw [suffix_succ]
    change (∑ b : Fin 2, (if M t a b = true then 1 else 0) * suffix M d (t + 1) b) =
      ∑ b : Fin 2, if M t a b then suffix M d (t + 1) b else 0
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all

/-- Both directed patterns have the same incidence count as the computable tuple model. -/
private theorem actual_copyDegree_eq (M : Transition widthTwo) (m : ℕ) (hm : 3 ≤ m + 1)
    (cycle : Bool) (v : Vertex widthTwo m) :
    DovzhenokOrientedIrregularity.copyDegree (DovzhenokOrientedIrregularity.pattern hm cycle)
      (DovzhenokOrientedIrregularity.host hm (actualTransition M) cycle) v = count M v := by
  obtain ⟨⟨i, hi⟩, a⟩ := v
  rw [DovzhenokOrientedIrregularity.copyDegree_eq_prefix_mul_suffix,
    count_eq_prefix_mul_suffix, actual_prefix_eq,
    actual_suffix_eq M (m - i) i (by omega) hi]

/-- For every k ≥ 1 the width-two host of order 2(k+5) has positive, distinct induced-copy degrees. -/
private theorem uniform_actual_witness (k : ℕ) (hk : 1 ≤ k) (cycle : Bool) :
    let degree := DovzhenokOrientedIrregularity.copyDegree
      (DovzhenokOrientedIrregularity.pattern (n := k + 5) (by omega) cycle)
      (DovzhenokOrientedIrregularity.host (by omega) (actualTransition (n := k + 5) (uniform k)) cycle)
    Fintype.card (DovzhenokOrientedIrregularity.Vertex (actualWidths (k + 5))) = 2 * (k + 5) ∧
      (∀ v, 0 < degree v) ∧ Function.Injective degree := by
  dsimp only
  have h : DovzhenokOrientedIrregularity.copyDegree
      (DovzhenokOrientedIrregularity.pattern (n := k + 5) (by omega) cycle)
      (DovzhenokOrientedIrregularity.host (by omega) (actualTransition (n := k + 5) (uniform k)) cycle) =
      @count widthTwo (k + 4) (uniform k) :=
    funext (actual_copyDegree_eq (uniform k) (k + 4) (by omega) cycle)
  rw [h]
  exact ⟨uniform_vertex_card k, uniform_counts_positive k,
    uniform_counts_injective k hk⟩

end Counts

open SmallWitnesses

/-- At every order at least three, each consistently directed path or cycle
admits a nontrivial finite simple oriented host in which the induced-copy
degrees are positive and pairwise distinct. The Boolean selects the path
(`false`) or cycle (`true`) before the host is chosen. -/
theorem exists_irregular_host (n : ℕ) (hn : 3 ≤ n) (cycle : Bool) :
    ∃ (V : Type) (finite : Fintype V) (G : OrientedGraph V),
      letI := finite
      2 ≤ Fintype.card V ∧
        (∀ v, 0 < copyDegree (pattern hn cycle) G v) ∧
        Function.Injective (copyDegree (pattern hn cycle) G) := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | rfl | hlarge
  · obtain ⟨hcard, hpositive, hinjective⟩ := boundary_three cycle
    exact ⟨Vertex widths3, inferInstance, host hn transitions3 cycle,
      by omega, hpositive, hinjective⟩
  · obtain ⟨hcard, hpositive, hinjective⟩ := boundary_four cycle
    exact ⟨Vertex widths4, inferInstance, host hn transitions4 cycle,
      by omega, hpositive, hinjective⟩
  · obtain ⟨hcard, hpositive, hinjective⟩ := boundary_five cycle
    exact ⟨Vertex widths5, inferInstance, host hn transitions5 cycle,
      by omega, hpositive, hinjective⟩
  · let k := n - 5
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hn_eq : n = k + 5 := by dsimp [k]; omega
    clear_value k
    subst n
    obtain ⟨hcard, hpositive, hinjective⟩ :=
      Counts.uniform_actual_witness k hk cycle
    exact ⟨Vertex (Counts.actualWidths (k + 5)), inferInstance,
      host hn (Counts.actualTransition (Counts.uniform k)) cycle,
      by omega, hpositive, hinjective⟩

end D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
