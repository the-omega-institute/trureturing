/- GID: D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularRealization
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularRealization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cancelling oriented attachments complete signed equitable lifts to regular degree. -/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Signed equitable lifts with cancelling attachments for oriented graph regularization. -/

namespace D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization

open scoped BigOperators Matrix
attribute [local instance 5] Classical.propDecidable
noncomputable section

public structure IsSigned {V : Type*} (A : Matrix V V ℂ) : Prop where
  skew (v w : V) : A w v = -A v w
  entry (v w : V) : A v w = 0 ∨ A v w = 1 ∨ A v w = -1

public theorem IsSigned.diag {V : Type*} {A : Matrix V V ℂ}
    (h : IsSigned A) (v : V) : A v v = 0 := by
  linear_combination (h.skew v v) / 2

@[expose] public def support {V : Type*} (A : Matrix V V ℂ) (h : IsSigned A) : SimpleGraph V where
  Adj v w := A v w ≠ 0
  symm := ⟨by intro v w hv; simpa [h.skew v w] using hv⟩
  loopless := ⟨by intro v hv; exact hv (h.diag v)⟩

@[expose] public def degree {V : Type*} [Fintype V] (A : Matrix V V ℂ) (v : V) : ℕ :=
  ∑ w, if A v w = 0 then 0 else 1

private theorem degree_eq_card {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (h : IsSigned A) (v : V) :
    degree A v = Fintype.card ((support A h).neighborSet v) := by
  rw [degree, Fintype.card_of_subtype (Finset.univ.filter fun w => A v w ≠ 0)]
  · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : A v w = 0 <;> simp [hw]
  · intro w
    simp [support]

public theorem degree_eq_graph_degree {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (h : IsSigned A) (v : V) :
    degree A v = (support A h).degree v :=
  (degree_eq_card A h v).trans ((support A h).card_neighborSet_eq_degree v)

/-- The internal vertices are the center, its three deleted neighbors, and the remaining
vertices in disjoint two-element sets. -/
private abbrev Gadget (n : ℕ) := Unit ⊕ (Fin 3 ⊕ (Fin n × Bool))

private theorem gadget_card (n : ℕ) : Fintype.card (Gadget n) = 2 * n + 4 := by
  simp
  omega

private abbrev center {n : ℕ} : Gadget n := .inl ()

private def gadgetAdj {n : ℕ} : Gadget n → Gadget n → Prop
  | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => True
  | .inr (.inl a), .inr (.inl b) => a ≠ b
  | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
  | .inr (.inr a), .inr (.inr b) => a.1 ≠ b.1
  | _, _ => False

private def gadgetGraph (n : ℕ) : SimpleGraph (Gadget n) where
  Adj := gadgetAdj
  symm := ⟨by
    rintro (a | (a | a)) (b | (b | b)) <;> simp [gadgetAdj, eq_comm]⟩
  loopless := ⟨by rintro (a | (a | a)) <;> simp [gadgetAdj]⟩

private theorem gadget_reachable {n : ℕ} (hn : 0 < n) (v : Gadget n) :
    (gadgetGraph n).Reachable center v := by
  let w : Gadget n := .inr (.inr (⟨0, hn⟩, false))
  rcases v with (_ | v)
  · exact .rfl
  rcases v with (a | a)
  · exact (show (gadgetGraph n).Adj center w from trivial).reachable.trans
      (show (gadgetGraph n).Adj w (.inr (.inl a)) from trivial).reachable
  · exact (show (gadgetGraph n).Adj center (.inr (.inr a)) from trivial).reachable

private theorem gadget_degree {n : ℕ} (v : Gadget n) :
    (∑ w, if (gadgetGraph n).Adj v w then (1 : ℕ) else 0) =
      if v = center then 2 * n else 2 * n + 2 := by
  have star (a : Fin 3) : (∑ b : Fin 3, if a ≠ b then (1 : ℕ) else 0) = 2 := by
    fin_cases a <;> decide
  have outside (a : Fin n) :
      (∑ b : Fin n, if a ≠ b then (2 : ℕ) else 0) = 2 * (n - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [show (Finset.univ.filter fun b : Fin n => a ≠ b) = Finset.univ.erase a by
      ext b; simp [eq_comm]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [mul_comm]
  have indicator (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
      (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
    by_cases e : Q
    · simp [e, h.mpr e]
    · have hP : ¬P := fun p => e (h.mp p)
      simp [e, hP]
  rcases v with (_ | (a | a))
  · simp [gadgetGraph, gadgetAdj, Fintype.sum_sum_type, mul_comm]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have left : (∑ b : Unit, if (gadgetGraph n).Adj (.inr (.inl a)) (.inl b)
        then (1 : ℕ) else 0) = 0 := by
      simp [gadgetGraph, gadgetAdj]
    have mid : (∑ b : Fin 3, if (gadgetGraph n).Adj (.inr (.inl a)) (.inr (.inl b))
        then (1 : ℕ) else 0) = 2 := by
      rw [← star a]
      exact Finset.sum_congr rfl fun b _ => indicator _ _ Iff.rfl
    have right : (∑ b : Fin n × Bool,
        if (gadgetGraph n).Adj (.inr (.inl a)) (.inr (.inr b)) then (1 : ℕ) else 0) = 2 * n := by
      simp [gadgetGraph, gadgetAdj, mul_comm]
    rw [left, mid, right]
    simp
    omega
  · have ha : 0 < n := Nat.zero_lt_of_lt a.1.isLt
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have left : (∑ b : Unit, if (gadgetGraph n).Adj (.inr (.inr a)) (.inl b)
        then (1 : ℕ) else 0) = 1 := by
      simp [gadgetGraph, gadgetAdj]
    have mid : (∑ b : Fin 3, if (gadgetGraph n).Adj (.inr (.inr a)) (.inr (.inl b))
        then (1 : ℕ) else 0) = 3 := by
      simp [gadgetGraph, gadgetAdj]
    have loc (b : Fin n) :
        (∑ c : Bool, if (gadgetGraph n).Adj (.inr (.inr a)) (.inr (.inr (b, c)))
          then (1 : ℕ) else 0) = if a.1 ≠ b then 2 else 0 := by
      calc
        _ = ∑ _ : Bool, if a.1 ≠ b then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun c _ =>
            indicator ((gadgetGraph n).Adj (.inr (.inr a)) (.inr (.inr (b, c))))
              (a.1 ≠ b) Iff.rfl
        _ = _ := by by_cases h : a.1 = b <;> simp [h]
    rw [left, mid]
    simp_rw [loc]
    rw [outside]
    simp
    omega

private def orient {V : Type*} [Fintype V] (g : SimpleGraph V) : Matrix V V ℂ :=
  fun v w => if g.Adj v w then
    if Fintype.equivFin V v < Fintype.equivFin V w then 1 else -1
  else 0

private theorem orient_signed {V : Type*} [Fintype V] (g : SimpleGraph V) :
    IsSigned (orient g) := by
  constructor
  · intro v w
    by_cases h : g.Adj v w
    · have hne : Fintype.equivFin V v ≠ Fintype.equivFin V w :=
        fun e => h.ne ((Fintype.equivFin V).injective e)
      rcases lt_or_gt_of_ne hne with hl | hl
      · simp [orient, h, h.symm, hl, not_lt_of_gt hl]
      · simp [orient, h, h.symm, hl, not_lt_of_gt hl]
    · have hs : ¬g.Adj w v := fun e => h e.symm
      simp [orient, h, hs]
  · intro v w
    by_cases h : g.Adj v w
    · unfold orient
      rw [ite_eq_left h]
      split <;> simp
    · simp [orient, h]

private theorem orient_ne_zero {V : Type*} [Fintype V] (g : SimpleGraph V) (v w : V) :
    orient g v w ≠ 0 ↔ g.Adj v w := by
  by_cases h : g.Adj v w
  · rw [orient, ite_eq_left h]
    split <;> simp [h]
  · simp [orient, h]

private def root {V : Type*} (M : Set V) (r : ℕ) (v : V) : ℕ :=
  if v ∈ M then 1 else r

private abbrev Cell {V : Type*} (M : Set V) (r : ℕ) (v : V) :=
  Fin (root M r v) × Fin (root M r v)

private abbrev Lift {V : Type*} (M : Set V) (r : ℕ) :=
  Σ v, Cell M r v

private def compatible {V : Type*} {M : Set V} {r : ℕ} (x y : Lift M r) : Prop :=
  x.1 ∈ M ∨ y.1 ∈ M ∨ x.2.1.val = y.2.1.val

private def liftMatrix {V : Type*} (M : Set V) (r : ℕ) (A : Matrix V V ℂ) :
    Matrix (Lift M r) (Lift M r) ℂ :=
  fun x y => if compatible x y then A x.1 y.1 else 0

private theorem lift_signed {V : Type*} {M : Set V} {r : ℕ} {A : Matrix V V ℂ}
    (hA : IsSigned A) : IsSigned (liftMatrix M r A) := by
  constructor
  · intro x y
    have hxy : compatible y x ↔ compatible x y := by unfold compatible; tauto
    by_cases hc : compatible x y <;> simp [liftMatrix, hxy, hc, hA.skew x.1 y.1]
  · intro x y
    by_cases hxy : compatible x y
    · simpa [liftMatrix, hxy] using hA.entry x.1 y.1
    · simp [liftMatrix, hxy]

private def blockSize {V : Type*} (M : Set V) (r : ℕ) (v w : V) : ℕ :=
  if v ∈ M then root M r w * root M r w else root M r w

private theorem block_sum {V : Type*} {M : Set V} {r : ℕ} {v w : V}
    {R : Type*} [AddCommMonoid R] (x : Cell M r v) (a : R) :
    (∑ y : Cell M r w, if compatible ⟨v, x⟩ ⟨w, y⟩ then a else 0) =
      blockSize M r v w • a := by
  by_cases hv : v ∈ M
  · simp [compatible, blockSize, hv, Fintype.card_prod]
  by_cases hw : w ∈ M
  · simp [compatible, blockSize, root, hv, hw]
  have hroot : root M r v = root M r w := by simp [root, hv, hw]
  let j : Fin (root M r w) := Fin.cast hroot x.1
  have hs (y : Cell M r w) : compatible ⟨v, x⟩ ⟨w, y⟩ ↔ j = y.1 := by
    simp [compatible, hv, hw, j, Fin.ext_iff]
  rw [Fintype.sum_prod_type, blockSize, ite_eq_right hv]
  have loc (i : Fin (root M r w)) :
      (∑ y : Fin (root M r w), if compatible ⟨v, x⟩ ⟨w, i, y⟩ then a else 0) =
        if j = i then root M r w • a else 0 := by
    by_cases hj : j = i
    · simp [hs, hj]
    · simp [hs, hj]
  simp_rw [loc]
  simp

private theorem lift_connected {V : Type*} {M : Set V} {r : ℕ} {A : Matrix V V ℂ}
    (hA : IsSigned A) (hc : (support A hA).Connected) (hM : M.Nonempty) (hr : 0 < r) :
    (support (liftMatrix M r A) (lift_signed hA)).Connected := by
  obtain ⟨v₀, hv₀⟩ := hM
  have root_pos (v : V) : 0 < root M r v := by
    by_cases hv : v ∈ M <;> simp [root, hv, hr]
  let o (v : V) : Fin (root M r v) := ⟨0, root_pos v⟩
  let x₀ : Lift M r := ⟨v₀, o v₀, o v₀⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨x₀, ?_⟩
  have all (v : V) : ∀ x : Cell M r v,
      (support (liftMatrix M r A) (lift_signed hA)).Reachable x₀ ⟨v, x⟩ := by
    have base := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc v₀ v)
    induction base with
    | refl =>
      intro x
      have hcard : root M r v₀ = 1 := ite_eq_left hv₀
      have hsub (j : Fin (root M r v₀)) : j = o v₀ := by
        apply Fin.ext
        have hj := j.isLt
        change j.val = 0
        omega
      have hx : x = (o v₀, o v₀) := Prod.ext (hsub x.1) (hsub x.2)
      subst x
      exact .rfl
    | @tail v w _ hvw ih =>
      intro y
      have hne : A v w ≠ 0 := hvw
      have hprev : ∃ x : Cell M r v, compatible ⟨v, x⟩ ⟨w, y⟩ := by
        by_cases hv : v ∈ M
        · exact ⟨(o v, o v), Or.inl hv⟩
        by_cases hw : w ∈ M
        · exact ⟨(o v, o v), Or.inr (Or.inl hw)⟩
        have hroot : root M r w = root M r v := by simp [root, hv, hw]
        exact ⟨(Fin.cast hroot y.1, o v), Or.inr (Or.inr rfl)⟩
      obtain ⟨x, hx⟩ := hprev
      exact (ih x).trans (show
        (support (liftMatrix M r A) (lift_signed hA)).Adj ⟨v, x⟩ ⟨w, y⟩ from
          by change (if compatible ⟨v, x⟩ ⟨w, y⟩ then A v w else 0) ≠ 0
             rwa [ite_eq_left hx]).reachable
  exact fun x => all x.1 x.2

private theorem lift_degree {V : Type*} [Fintype V] {M : Set V} {r : ℕ}
    (A : Matrix V V ℂ) (x : Lift M r) :
    degree (liftMatrix M r A) x =
      ∑ w, if A x.1 w = 0 then 0 else blockSize M r x.1 w := by
  rw [degree, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ y : Cell M r w, if compatible x ⟨w, y⟩ then
        (if A x.1 w = 0 then 0 else (1 : ℕ)) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : compatible x ⟨w, y⟩ <;> simp [liftMatrix, h]
    _ = _ := by
      rw [block_sum x.2]
      split <;> simp

private def cellDegree {V : Type*} [Fintype V] (M : Set V) (r : ℕ)
    (A : Matrix V V ℂ) (v : V) : ℕ :=
  ∑ w, if A v w = 0 then 0 else blockSize M r v w

private theorem cellDegree_marked {V : Type*} [Fintype V] {M : Set V} {r : ℕ}
    {A : Matrix V V ℂ} (indep : ∀ v ∈ M, ∀ w ∈ M, A v w = 0)
    {v : V} (hv : v ∈ M) :
    cellDegree M r A v = degree A v * (r * r) := by
  rw [cellDegree, degree, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ M
  · simp [indep v hv w hw]
  · by_cases he : A v w = 0 <;> simp [blockSize, root, hv, hw, he]

private theorem cellDegree_unmarked {V : Type*} [Fintype V] {M : Set V} {r : ℕ}
    {A : Matrix V V ℂ} (hr : 0 < r) {v : V} (hv : v ∉ M) :
    cellDegree M r A v ≤ degree A v * r := by
  rw [cellDegree, degree, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  by_cases he : A v w = 0
  · simp [he]
  by_cases hw : w ∈ M <;> simp [he, blockSize, root, hv, hw, Nat.one_le_iff_ne_zero.mpr hr.ne']

section Attachments

variable {V P W : Type*} (ends : P × Bool ↪ V) (copies : P → ℕ) (n : ℕ)

private abbrev Copy (copies : P → ℕ) := Σ p, Fin (copies p)

private abbrev Extra (copies : P → ℕ) (n : ℕ) := Copy copies × Gadget n

private def attachment (x : V) (y : Extra copies n) : ℂ :=
  if y.2 = center then
    (if x = ends (y.1.1, false) then 1 else 0) -
      (if x = ends (y.1.1, true) then 1 else 0)
  else 0

private theorem distinct_ends (p : P) : ends (p, false) ≠ ends (p, true) :=
  fun h => Bool.false_ne_true (congrArg Prod.snd (ends.injective h))

private def completed (A : Matrix V V ℂ) :
    Matrix (V ⊕ Extra copies n) (V ⊕ Extra copies n) ℂ :=
  fun x y => match x, y with
  | .inl x, .inl y => A x y
  | .inl x, .inr y => attachment ends copies n x y
  | .inr x, .inl y => -attachment ends copies n y x
  | .inr x, .inr y => if x.1 = y.1 then orient (gadgetGraph n) x.2 y.2 else 0

private theorem completed_signed {A : Matrix V V ℂ} (hA : IsSigned A) :
    IsSigned (completed ends copies n A) := by
  have ent (x : V) (y : Extra copies n) :
      attachment ends copies n x y = 0 ∨ attachment ends copies n x y = 1 ∨
        attachment ends copies n x y = -1 := by
    by_cases hc : y.2 = center
    · by_cases hl : x = ends (y.1.1, false) <;> by_cases hr : x = ends (y.1.1, true) <;>
        simp [attachment, hc, hl, hr]
    · simp [attachment, hc]
  constructor
  · rintro (x | x) (y | y)
    · exact hA.skew x y
    · rfl
    · exact (neg_neg _).symm
    · by_cases h : x.1 = y.1
      · simpa only [completed, ite_eq_left h, ite_eq_left h.symm] using
          (orient_signed (gadgetGraph n)).skew x.2 y.2
      · simp [completed, h, Ne.symm h]
  · rintro (x | x) (y | y)
    · exact hA.entry x y
    · exact ent x y
    · rcases ent y x with h | h | h <;> simp [completed, h]
    · by_cases h : x.1 = y.1
      · simpa [completed, h] using (orient_signed (gadgetGraph n)).entry x.2 y.2
      · simp [completed, h]

private theorem attachment_ne_zero (x : V) (y : Extra copies n) :
    attachment ends copies n x y ≠ 0 ↔
      y.2 = center ∧ (x = ends (y.1.1, false) ∨ x = ends (y.1.1, true)) := by
  by_cases hc : y.2 = center
  · by_cases hl : x = ends (y.1.1, false)
    · simp [attachment, hc, hl]
    · by_cases hr : x = ends (y.1.1, true) <;> simp [attachment, hc, hl, hr]
  · simp [attachment, hc]

private theorem completed_connected {A : Matrix V V ℂ} (hA : IsSigned A)
    (hc : (support A hA).Connected) (hn : 0 < n) :
    (support (completed ends copies n A) (completed_signed ends copies n hA)).Connected := by
  let g := support (completed ends copies n A) (completed_signed ends copies n hA)
  obtain ⟨v, hv⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp hc
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl v, ?_⟩
  let old : support A hA →g g := ⟨Sum.inl, fun h => h⟩
  rintro (x | ⟨c, x⟩)
  · exact (hv x).map old
  · let gadget : gadgetGraph n →g g :=
      ⟨fun z => .inr (c, z), by
        intro a b h
        change (if c = c then orient (gadgetGraph n) a b else 0) ≠ 0
        rw [ite_eq_left rfl, orient_ne_zero]
        exact h⟩
    have link : g.Adj (.inl (ends (c.1, false))) (.inr (c, center)) := by
      change attachment ends copies n (ends (c.1, false)) (c, center) ≠ 0
      exact (attachment_ne_zero ends copies n _ _).mpr ⟨rfl, Or.inl rfl⟩
    exact ((hv (ends (c.1, false))).map old).trans
      (link.reachable.trans ((gadget_reachable hn x).map gadget))

variable [Fintype V] [Fintype P]

private theorem count_support (a : ℂ) :
    (if a = 0 then (0 : ℕ) else 1) = if a ≠ 0 then 1 else 0 := by
  by_cases h : a = 0 <;> simp [h]

private theorem old_degree {A : Matrix V V ℂ} (x : V) :
    degree (completed ends copies n A) (.inl x) = degree A x +
      ∑ p : P, if x = ends (p, false) ∨ x = ends (p, true) then copies p else 0 := by
  rw [degree, Fintype.sum_sum_type]
  change degree A x + (∑ y : Extra copies n, if attachment ends copies n x y = 0 then 0 else 1) = _
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  have loc (j : Fin (copies p)) :
      (∑ z : Gadget n, if attachment ends copies n x (⟨p, j⟩, z) = 0 then 0 else 1) =
        if x = ends (p, false) ∨ x = ends (p, true) then 1 else 0 := by
    by_cases h : x = ends (p, false) ∨ x = ends (p, true)
    · have hz (z : Gadget n) :
          (attachment ends copies n x (⟨p, j⟩, z) ≠ 0) ↔ z = center := by
        rw [attachment_ne_zero]
        simp [h]
      simp_rw [count_support, hz]
      simp [h]
    · have hz (z : Gadget n) : attachment ends copies n x (⟨p, j⟩, z) = 0 :=
        not_not.mp (fun hne => h ((attachment_ne_zero ends copies n _ _).mp hne).2)
      simp [hz, h]
  simp_rw [loc]
  split <;> simp_all

private theorem extra_degree {A : Matrix V V ℂ} (y : Extra copies n) :
    degree (completed ends copies n A) (.inr y) = Fintype.card (Gadget n) - 2 := by
  rw [gadget_card]
  rw [degree, Fintype.sum_sum_type]
  have cross :
      (∑ x : V, if completed ends copies n A (.inr y) (.inl x) = 0 then 0 else 1) =
        if y.2 = center then 2 else 0 := by
    by_cases hc : y.2 = center
    · rw [ite_eq_left hc]
      calc
        _ = ∑ x : V, ((if x = ends (y.1.1, false) then 1 else 0) +
            if x = ends (y.1.1, true) then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          change (if -attachment ends copies n x y = 0 then 0 else 1) = _
          simp only [neg_eq_zero, count_support, attachment_ne_zero, hc, true_and]
          by_cases hl : x = ends (y.1.1, false)
          · simp [hl]
          · by_cases hr : x = ends (y.1.1, true) <;> simp [hl, hr]
        _ = _ := by simp [Finset.sum_add_distrib]
    · have hz (x : V) : attachment ends copies n x y = 0 := by simp [attachment, hc]
      simp [completed, hz, hc]
  have inside :
      (∑ z : Extra copies n, if completed ends copies n A (.inr y) (.inr z) = 0 then 0 else 1) =
        if y.2 = center then 2 * n else 2 * n + 2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ c : Copy copies, if y.1 = c then
          (∑ z : Gadget n, if (gadgetGraph n).Adj y.2 z then (1 : ℕ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases he : y.1 = c
        · simp only [he, completed, ite_true, count_support, orient_ne_zero]
        · simp [completed, he]
      _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]; exact gadget_degree y.2
  rw [cross, inside]
  split <;> omega

private def extend (Q : Matrix V W ℂ) : Matrix (V ⊕ Extra copies n) W ℂ :=
  fun x w => match x with
  | .inl x => Q x w
  | .inr _ => 0

private theorem extend_gram (Q : Matrix V W ℂ) :
    (extend copies n Q)ᴴ * extend copies n Q = Qᴴ * Q := by
  ext a b
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, extend]

private theorem extend_intertwines (A : Matrix V V ℂ) (B : Matrix W W ℂ) [Fintype W]
    (Q : Matrix V W ℂ) (hQ : A * Q = Q * B)
    (hp : ∀ p w, Q (ends (p, false)) w = Q (ends (p, true)) w) :
    completed ends copies n A * extend copies n Q = extend copies n Q * B := by
  ext x w
  rcases x with (x | y)
  · simpa [Matrix.mul_apply, Fintype.sum_sum_type, completed, extend] using
      congrFun (congrFun hQ x) w
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, completed, extend, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    by_cases hc : y.2 = center
    · simp only [attachment, hc, ite_true, neg_sub, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul]
      simp [hp]
    · simp [attachment, hc]

end Attachments

section Normalization

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Set V} {r : ℕ}

private def inclusion (M : Set V) (r : ℕ) : Matrix (Lift M r) V ℂ :=
  fun x v => if x.1 = v then (root M r v : ℂ)⁻¹ else 0

private theorem inclusion_gram (hr : 0 < r) :
    (inclusion M r)ᴴ * inclusion M r = 1 := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl]
    have root_ne : (root M r u : ℂ) ≠ 0 := by
      by_cases hu : u ∈ M <;> simp [root, hu, hr.ne']
    have inner (w : V) : (∑ x : Cell M r w,
        star (inclusion M r ⟨w, x⟩ u) * inclusion M r ⟨w, x⟩ u) =
        if w = u then 1 else 0 := by
      by_cases h : w = u
      · subst w
        simp [inclusion, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
        field_simp
      · simp [inclusion, h]
    simp_rw [Matrix.conjTranspose_apply, inner]
    simp
  · rw [ite_eq_right huv]
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : w = u
    · subst w
      simp [inclusion, huv]
    · simp [inclusion, h]

private theorem lift_intertwines (A : Matrix V V ℂ) (hr : 0 < r)
    (indep : ∀ v ∈ M, ∀ w ∈ M, A v w = 0) :
    liftMatrix M r A * inclusion M r = inclusion M r * ((r : ℂ) • A) := by
  ext x w
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
  have lhs : (∑ v, ∑ y : Cell M r v, liftMatrix M r A x ⟨v, y⟩ *
      inclusion M r ⟨v, y⟩ w) =
      blockSize M r x.1 w • (A x.1 w * (root M r w : ℂ)⁻¹) := by
    rw [Finset.sum_eq_single w]
    · calc
        _ = ∑ y : Cell M r w, if compatible x ⟨w, y⟩ then
            A x.1 w * (root M r w : ℂ)⁻¹ else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : compatible x ⟨w, y⟩ <;> simp [liftMatrix, inclusion, h]
        _ = _ := block_sum x.2 _
    · intro v _ hv
      simp [inclusion, hv]
    · simp
  have rhs : (∑ v, inclusion M r x v * ((r : ℂ) • A) v w) =
      (root M r x.1 : ℂ)⁻¹ * ((r : ℂ) * A x.1 w) := by
    simp [inclusion, Matrix.smul_apply, smul_eq_mul, ite_mul]
  rw [lhs, rhs, nsmul_eq_mul]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hx : x.1 ∈ M <;> by_cases hw : w ∈ M
  · simp [indep x.1 hx w hw]
  · simp only [blockSize, root, ite_eq_left hx, ite_eq_right hw, Nat.cast_mul,
      Nat.cast_one, inv_one, one_mul]
    field_simp
  · simp only [blockSize, root, ite_eq_right hx, ite_eq_left hw, Nat.cast_one, inv_one,
      mul_one, one_mul]
    field_simp
  · simp only [blockSize, root, ite_eq_right hx, ite_eq_right hw]
    field_simp

end Normalization

section Pairing

variable {V : Type*} {M : Set V}

private abbrev Pair (M : Set V) (k : ℕ) := Σ _ : {v // v ∉ M}, Fin (2 * k) × Fin k

private def pairedCells (M : Set V) (k : ℕ) :
    Pair M k × Bool ≃ {x : Lift M (2 * k) // x.1 ∉ M} :=
  (Equiv.sigmaProdDistrib _ Bool).trans <|
    (Equiv.sigmaCongrRight fun v => Fintype.equivOfCardEq (by
      simp [root, v.property]
      ring)).trans <|
    (Equiv.subtypeSigmaEquiv (Cell M (2 * k)) (fun v => v ∉ M)).symm

private def endpoints (M : Set V) (k : ℕ) : Pair M k × Bool ↪ Lift M (2 * k) :=
  (pairedCells M k).toEmbedding.trans (Function.Embedding.subtype _)

private theorem endpoints_base (k : ℕ) (p : Pair M k) (b : Bool) :
    (endpoints M k (p, b)).1 = p.1.val := rfl

private theorem endpoint_surjective (k : ℕ) (x : Lift M (2 * k)) (hx : x.1 ∉ M) :
    ∃ p : Pair M k, ∃ b : Bool, endpoints M k (p, b) = x := by
  obtain ⟨⟨p, b⟩, h⟩ := (pairedCells M k).surjective ⟨x, hx⟩
  exact ⟨p, b, congrArg Subtype.val h⟩

private theorem endpoint_incidence (k : ℕ) (p q : Pair M k) (b : Bool) :
    (endpoints M k (p, b) = endpoints M k (q, false) ∨
      endpoints M k (p, b) = endpoints M k (q, true)) ↔ p = q := by
  constructor
  · rintro (h | h)
    · exact congrArg Prod.fst ((endpoints M k).injective h)
    · exact congrArg Prod.fst ((endpoints M k).injective h)
  · rintro rfl
    cases b <;> simp

end Pairing

private def markedVertex {V : Type*} {M : Set V} (r : ℕ) (v : M) : Lift M r :=
  ⟨v.val, ⟨0, by simp [root, v.property]⟩, ⟨0, by simp [root, v.property]⟩⟩

private theorem markedVertex_eq {V : Type*} {M : Set V} {r : ℕ} {v : M}
    {x : Lift M r} (hx : x.1 = v.val) : x = markedVertex r v := by
  rcases x with ⟨w, x⟩
  change w = v.val at hx
  subst w
  congr 1
  apply Prod.ext <;> apply Fin.ext
  · simpa [root, v.property] using x.1.isLt
  · simpa [root, v.property] using x.2.isLt

universe u

public structure RegularLift {V : Type u} [Fintype V] [DecidableEq V]
    (M : Set V) (δ r : ℕ) (A : Matrix V V ℂ) where
  vertex : Type u
  [finiteVertex : Fintype vertex]
  [decidableVertex : DecidableEq vertex]
  adjacency : Matrix vertex vertex ℂ
  signed : IsSigned adjacency
  connected : (support adjacency signed).Connected
  regular : (support adjacency signed).IsRegularOfDegree (δ * r ^ 2)
  marked : M ↪ vertex
  Q : Matrix vertex V ℂ
  gram : Qᴴ * Q = 1
  intertwines : adjacency * Q = Q * ((r : ℂ) • A)
  markedRow (v : M) (w : V) : Q (marked v) w = if v.val = w then 1 else 0
  markedColumn (v : M) (x : vertex) : Q x v.val = if x = marked v then 1 else 0
  otherRows (x : vertex) (hx : x ∉ Set.range marked) :
    (∀ w, Q x w = 0) ∨
      ∃ v ∉ M, ∀ w, Q x w = if v = w then (r : ℂ)⁻¹ else 0

/-- Give a connected signed support constant degree, preserving singleton columns at the
independent marked vertices. Each other original cell has two coordinates of size r. -/
public theorem regularLift {V : Type u} [Fintype V] [DecidableEq V]
    {M : Set V} {δ r : ℕ} {A : Matrix V V ℂ}
    (hA : IsSigned A) (hc : (support A hA).Connected) (hM : M.Nonempty)
    (indep : ∀ v ∈ M, ∀ w ∈ M, A v w = 0)
    (positive : 0 < δ) (uniform : ∀ v ∈ M, degree A v = δ)
    (even : Even r) (hr : 2 ≤ r) (bound : ∀ v, degree A v ≤ δ * r) :
    Nonempty (RegularLift M δ r A) := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp even
  have hrpos : 0 < 2 * k := by omega
  have hk : 0 < k := by omega
  let D := δ * (2 * k) ^ 2
  let half := δ * (k * (2 * k))
  let n := half - 1
  have hhalf : 1 < half := by
    have h₁ : 1 ≤ δ * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero positive.ne' hk.ne')
    have h₂ := Nat.mul_le_mul_right (2 * k) h₁
    simp only [one_mul, mul_assoc] at h₂
    exact lt_of_lt_of_le (by omega) h₂
  have hn : 0 < n := by dsimp [n]; omega
  have hD : D = 2 * n + 2 := by
    have h : D = 2 * half := by dsimp [D, half]; ring
    dsimp [n]
    omega
  let E := endpoints M k
  let copies (p : Pair M k) := D - cellDegree M (2 * k) A p.1.val
  let B := liftMatrix M (2 * k) A
  let L := inclusion M (2 * k)
  let i : M ↪ (Lift M (2 * k) ⊕ Extra copies n) :=
    ⟨fun v => .inl (markedVertex (2 * k) v), by
      intro a b h
      exact Subtype.ext (congrArg Sigma.fst (Sum.inl.inj h))⟩
  have cancel (p : Pair M k) (w : V) : L (E (p, false)) w = L (E (p, true)) w := by
    change inclusion M (2 * k) (endpoints M k (p, false)) w =
      inclusion M (2 * k) (endpoints M k (p, true)) w
    unfold inclusion
    rw [endpoints_base, endpoints_base]
  refine ⟨{
    vertex := Lift M (2 * k) ⊕ Extra copies n
    adjacency := completed E copies n B
    signed := completed_signed E copies n (lift_signed hA)
    connected := completed_connected E copies n (lift_signed hA) (lift_connected hA hc hM hrpos) hn
    marked := i
    Q := extend copies n L
    gram := (extend_gram copies n L).trans (inclusion_gram hrpos)
    intertwines := extend_intertwines E copies n B _ L (lift_intertwines A hrpos indep) cancel
    regular := ?_
    markedRow := ?_
    markedColumn := ?_
    otherRows := ?_ }⟩
  · intro x
    rw [← degree_eq_graph_degree]
    rcases x with (x | y)
    · rw [old_degree, lift_degree]
      change cellDegree M (2 * k) A x.1 + _ = D
      by_cases hx : x.1 ∈ M
      · have none (p : Pair M k) : ¬(x = E (p, false) ∨ x = E (p, true)) := by
          have no (b : Bool) (h : x = E (p, b)) : False := by
            have hb : x.1 = p.1.val := congrArg Sigma.fst h
            exact p.1.property (hb ▸ hx)
          rintro (h | h)
          · exact no false h
          · exact no true h
        simp [none, cellDegree_marked indep hx, uniform _ hx, D, pow_two]
      · obtain ⟨p, b, hp⟩ := endpoint_surjective k x hx
        have hbound : cellDegree M (2 * k) A x.1 ≤ D := calc
          _ ≤ degree A x.1 * (2 * k) := cellDegree_unmarked hrpos hx
          _ ≤ (δ * (2 * k)) * (2 * k) := Nat.mul_le_mul_right _ (bound x.1)
          _ = D := by simp [D, pow_two, Nat.mul_assoc]
        have inc (q : Pair M k) : (x = E (q, false) ∨ x = E (q, true)) ↔ p = q := by
          rw [← hp]
          exact endpoint_incidence k p q b
        simp_rw [inc]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        have hbase : p.1.val = x.1 := congrArg Sigma.fst hp
        change cellDegree M (2 * k) A x.1 + (D - cellDegree M (2 * k) A p.1.val) = D
        rw [hbase]
        exact Nat.add_sub_of_le hbound
    · rw [extra_degree, gadget_card]
      change 2 * n + 4 - 2 = D
      omega
  · intro v w
    change inclusion M (2 * k) (markedVertex (2 * k) v) w = _
    by_cases h : v.val = w
    · subst w
      simp [inclusion, markedVertex, root, v.property]
    · simp [inclusion, markedVertex, h]
  · intro v x
    rcases x with (x | y)
    · by_cases h : x.1 = v.val
      · have hx := markedVertex_eq h
        subst x
        change inclusion M (2 * k) (markedVertex (2 * k) v) v.val =
          if i v = i v then 1 else 0
        simp [inclusion, markedVertex, root, v.property]
      · have hx : Sum.inl x ≠ i v := fun e => h (congrArg Sigma.fst (Sum.inl.inj e))
        simp [extend, L, inclusion, h, hx]
    · change (0 : ℂ) = if Sum.inr y = Sum.inl (markedVertex (2 * k) v) then 1 else 0
      simp
  · intro x hx
    rcases x with (x | y)
    · have left : x.1 ∉ M := by
        intro h
        exact hx ⟨⟨x.1, h⟩, congrArg Sum.inl (markedVertex_eq rfl).symm⟩
      exact Or.inr ⟨x.1, left, fun w => by
        by_cases hw : x.1 = w
        · subst w
          simp [extend, L, inclusion, root, left]
        · simp [extend, L, inclusion, hw]⟩
    · exact Or.inl fun _ => rfl

end

end D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
