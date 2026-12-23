/- GID: D5/S3/Geometry/Gluing/EdgeLabelQuotas
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/EdgeLabelQuotas
   mirror-E: none(waiver:universal-finite-quota-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.BigOperators]
   utility: none
   digest: Complementary endpoint quotas encode edge labels and preserve weighted state sums. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-! # Edge labeling as a finite quota problem -/

set_option autoImplicit false

namespace D5.S3.Geometry.Gluing.EdgeLabelQuotas

open Finset
open scoped BigOperators

variable {V E : Type*} (tail head : E → V)

/-- A row is a table entry giving one label to each edge incident to its vertex.
The labels are the integers from zero through the quota `k`. -/
abbrev Row (k : ℕ) (v : V) := {e : E // tail e = v ∨ head e = v} → Fin (k + 1)

/-- The item index contains a vertex and one of its local table rows. -/
abbrev Item (k : ℕ) := Σ v, Row tail head k v

variable [Fintype V] [DecidableEq V] {k : ℕ}

/-- An edge column takes the label at the tail row and the complement at the head row. -/
def contribution (e : E) (i : Item tail head k) : ℕ :=
  (if h : tail e = i.1 then (i.2 ⟨e, Or.inl h⟩).val else 0) +
  (if h : head e = i.1 then k - (i.2 ⟨e, Or.inr h⟩).val else 0)

/-- Row columns have target one and the edge columns have target `k`. -/
def Feasible (items : Finset (Item tail head k)) : Prop :=
  (∀ v, (items.filter fun i => i.1 = v).card = 1) ∧
    ∀ e, ∑ i ∈ items, contribution tail head e i = k

private def rowEmbedding (rows : ∀ v, Row tail head k v) : V ↪ Item tail head k :=
  ⟨fun v => ⟨v, rows v⟩, fun _ _ h => congrArg Sigma.fst h⟩

private def rowItems (rows : ∀ v, Row tail head k v) : Finset (Item tail head k) :=
  univ.map (rowEmbedding tail head rows)

private theorem rowItems_filter (rows : ∀ v, Row tail head k v) (v : V) :
    (rowItems tail head rows).filter (fun i => i.1 = v) = {⟨v, rows v⟩} := by
  ext i
  constructor
  · intro hi
    obtain ⟨hj, hv⟩ := mem_filter.mp hi
    obtain ⟨u, _, rfl⟩ := mem_map.mp hj
    change u = v at hv
    subst u
    exact mem_singleton_self _
  · intro hi
    obtain rfl := mem_singleton.mp hi
    exact mem_filter.mpr ⟨mem_map.mpr ⟨v, mem_univ _, rfl⟩, rfl⟩

private theorem edgeColumn (rows : ∀ v, Row tail head k v) (e : E) :
    (∑ i ∈ rowItems tail head rows, contribution tail head e i) =
      (rows (tail e) ⟨e, Or.inl rfl⟩).val +
        (k - (rows (head e) ⟨e, Or.inr rfl⟩).val) := by
  rw [rowItems, sum_map]
  change (∑ v, contribution tail head e ⟨v, rows v⟩) = _
  simp only [contribution, sum_add_distrib]
  rw [sum_eq_single (tail e), sum_eq_single (head e)]
  · simp
  all_goals first
    | exact fun h => (h (mem_univ _)).elim
    | exact fun v _ h => dite_eq_right (Ne.symm h)

private theorem rowItems_injective :
    Function.Injective (rowItems tail head (k := k)) := by
  intro rows rows' h
  funext v
  have hv := congrArg (fun s => s.filter fun i => i.1 = v) h
  simp only [rowItems_filter, singleton_inj, Sigma.mk.inj_iff] at hv
  exact eq_of_heq hv.2

omit [Fintype V] in
private theorem exists_row (items : Finset (Item tail head k))
    (h : ∀ v, (items.filter fun i => i.1 = v).card = 1) (v : V) :
    ∃ row : Row tail head k v, items.filter (fun i => i.1 = v) = {⟨v, row⟩} := by
  obtain ⟨⟨u, row⟩, hr⟩ := card_eq_one.mp (h v)
  have hm : (⟨u, row⟩ : Item tail head k) ∈ items.filter (fun i => i.1 = v) := by
    rw [hr]
    exact mem_singleton_self _
  have huv : u = v := (mem_filter.mp hm).2
  subst u
  exact ⟨row, hr⟩

private noncomputable def rowsOf (items : Finset (Item tail head k))
    (h : ∀ v, (items.filter fun i => i.1 = v).card = 1) (v : V) :
    Row tail head k v :=
  Classical.choose (exists_row tail head items h v)

private theorem rowItems_rowsOf (items : Finset (Item tail head k))
    (h : ∀ v, (items.filter fun i => i.1 = v).card = 1) :
    rowItems tail head (rowsOf tail head items h) = items := by
  have hr (v : V) :
      items.filter (fun i => i.1 = v) = {⟨v, rowsOf tail head items h v⟩} :=
    Classical.choose_spec (exists_row tail head items h v)
  ext i
  have hh := rowItems_filter tail head (rowsOf tail head items h) i.1
  simpa only [mem_filter, and_true] using
    (Finset.ext_iff.mp (hh.trans (hr i.1).symm) i)

/-- Restrict a global edge labeling to one vertex table. -/
def restrictLabels (labels : E → Fin (k + 1)) (v : V) : Row tail head k v :=
  fun e => labels e.val

/-- Arbitrary finite edge labels correspond bijectively to selected item subsets satisfying
the unit vertex quotas and complementary edge quotas. Parallel edges retain their identities. -/
noncomputable def labelingEquiv :
    (E → Fin (k + 1)) ≃ {items : Finset (Item tail head k) // Feasible tail head items} where
  toFun labels := ⟨rowItems tail head (restrictLabels tail head labels), by
    constructor
    · intro v
      rw [rowItems_filter, card_singleton]
    · intro e
      rw [edgeColumn]
      have hh := (labels e).isLt
      change (labels e).val + (k - (labels e).val) = k
      omega⟩
  invFun s e := rowsOf tail head s.val s.property.1 (tail e) ⟨e, Or.inl rfl⟩
  left_inv labels := by
    have h := rowItems_rowsOf tail head (rowItems tail head (restrictLabels tail head labels))
      (fun v => by rw [rowItems_filter, card_singleton])
    have he := rowItems_injective tail head h
    exact funext fun e => congrFun (congrFun he (tail e)) ⟨e, Or.inl rfl⟩
  right_inv s := by
    apply Subtype.ext
    change rowItems tail head _ = s.val
    rw [← rowItems_rowsOf tail head s.val s.property.1]
    congr 1
    funext v e
    obtain ⟨e, he⟩ := e
    rcases he with ht | hh
    · subst v
      rfl
    · subst v
      have hq := s.property.2 e
      rw [← rowItems_rowsOf tail head s.val s.property.1, edgeColumn] at hq
      have hb := (rowsOf tail head s.val s.property.1 (head e) ⟨e, Or.inr rfl⟩).isLt
      apply Fin.ext
      change (rowsOf tail head s.val s.property.1 (tail e) ⟨e, Or.inl rfl⟩).val =
        (rowsOf tail head s.val s.property.1 (head e) ⟨e, Or.inr rfl⟩).val
      omega

/-- Arbitrary item weights yield the same state sum, including independent table
variables when the coefficient semiring is a polynomial ring. -/
theorem weighted_sum [Fintype E] [DecidableEq E] {R : Type*} [CommSemiring R]
    [Fintype {items : Finset (Item tail head k) // Feasible tail head items}]
    (weight : Item tail head k → R) :
    (∑ labels : E → Fin (k + 1), ∏ v, weight ⟨v, restrictLabels tail head labels v⟩) =
      ∑ items : {items : Finset (Item tail head k) // Feasible tail head items},
        ∏ i ∈ items.val, weight i := by
  classical
  apply Fintype.sum_equiv (labelingEquiv tail head)
  intro labels
  change _ = ∏ i ∈ rowItems tail head (restrictLabels tail head labels), weight i
  rw [rowItems, prod_map]
  rfl

end D5.S3.Geometry.Gluing.EdgeLabelQuotas
