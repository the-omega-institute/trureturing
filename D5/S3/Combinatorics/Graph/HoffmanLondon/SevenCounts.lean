/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Depth-class recurrences compute the four order-seven counts for Problem 6.2. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.SevenVertices
import Mathlib.Tactic.NormNum

/-! The four order-seven homomorphism counts for Galvin et al., Problem 6.2. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph
open scoped BigOperators

/-- The four levels of the target tree in root-to-leaf order. -/
abbrev BVertex := Unit ⊕ Fin 27 ⊕ (Fin 27 × Fin 9) ⊕ (Fin 27 × Fin 9 × Fin 81)

namespace BVertex

abbrev root : BVertex := .inl ()
abbrev first (i : Fin 27) : BVertex := .inr (.inl i)
abbrev second (i : Fin 27) (j : Fin 9) : BVertex := .inr (.inr (.inl (i, j)))
abbrev third (i : Fin 27) (j : Fin 9) (k : Fin 81) : BVertex :=
  .inr (.inr (.inr (i, j, k)))

/-- The depth of a vertex in `B`. -/
def depth : BVertex → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

/-- Adjacent levels agree on all coordinates of the parent. -/
def adjacent : BVertex → BVertex → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl i), .inr (.inr (.inl (j, _))) => i = j
  | .inr (.inr (.inl (i, _))), .inr (.inl j) => i = j
  | .inr (.inr (.inl (i, j))), .inr (.inr (.inr (i', j', _))) => i = i' ∧ j = j'
  | .inr (.inr (.inr (i, j, _))), .inr (.inr (.inl (i', j'))) => i = i' ∧ j = j'
  | _, _ => False

end BVertex

open BVertex

/-- The target tree with branching numbers 27, 9 and 81. -/
def B : SimpleGraph BVertex where
  Adj := adjacent
  symm.symm := by
    rintro (u | u | ⟨i, j⟩ | ⟨i, j, k⟩) (v | v | ⟨i', j'⟩ | ⟨i', j', k'⟩) <;>
      simp [adjacent, eq_comm, and_comm]
  loopless.irrefl := by
    rintro (u | u | ⟨i, j⟩ | ⟨i, j, k⟩) <;> simp [adjacent]

theorem b_card : Nat.card BVertex = 19954 := by
  norm_num [BVertex, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]

private def rootNeighbors : Fin 27 ≃ B.neighborSet root where
  toFun i := ⟨first i, trivial⟩
  invFun := by
    rintro ⟨(_ | i | ⟨_, _⟩ | ⟨_, _, _⟩), h⟩
    · exact False.elim h
    · exact i
    · exact False.elim h
    · exact False.elim h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(_ | i | ⟨_, _⟩ | ⟨_, _, _⟩), h⟩
    · exact False.elim h
    · rfl
    · exact False.elim h
    · exact False.elim h

private def firstNeighbors (i : Fin 27) : Unit ⊕ Fin 9 ≃ B.neighborSet (first i) where
  toFun
    | .inl _ => ⟨root, trivial⟩
    | .inr j => ⟨second i j, rfl⟩
  invFun := by
    rintro ⟨(_ | _ | ⟨_, j⟩ | ⟨_, _, _⟩), h⟩
    · exact .inl ()
    · exact False.elim h
    · exact .inr j
    · exact False.elim h
  left_inv := by rintro (⟨⟩ | j) <;> rfl
  right_inv := by
    rintro ⟨(⟨⟩ | _ | ⟨i', j⟩ | ⟨_, _, _⟩), h⟩
    · rfl
    · exact False.elim h
    · change i = i' at h
      subst i'
      rfl
    · exact False.elim h

private def secondNeighbors (i : Fin 27) (j : Fin 9) :
    Unit ⊕ Fin 81 ≃ B.neighborSet (second i j) where
  toFun
    | .inl _ => ⟨first i, rfl⟩
    | .inr k => ⟨third i j k, ⟨rfl, rfl⟩⟩
  invFun := by
    rintro ⟨(_ | _ | ⟨_, _⟩ | ⟨_, _, k⟩), h⟩
    · exact False.elim h
    · exact .inl ()
    · exact False.elim h
    · exact .inr k
  left_inv := by rintro (⟨⟩ | k) <;> rfl
  right_inv := by
    rintro ⟨(_ | i' | ⟨_, _⟩ | ⟨i', j', k⟩), h⟩
    · exact False.elim h
    · change i = i' at h
      subst i'
      rfl
    · exact False.elim h
    · change i = i' ∧ j = j' at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

private def thirdNeighbors (i : Fin 27) (j : Fin 9) (k : Fin 81) :
    Unit ≃ B.neighborSet (third i j k) where
  toFun _ := ⟨second i j, ⟨rfl, rfl⟩⟩
  invFun _ := ()
  left_inv := by
    rintro ⟨⟩
    rfl
  right_inv := by
    rintro ⟨(_ | _ | ⟨i', j'⟩ | ⟨_, _, _⟩), h⟩
    · exact False.elim h
    · exact False.elim h
    · change i = i' ∧ j = j' at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · exact False.elim h

instance bDecidableAdj : DecidableRel B.Adj := by
  rintro (u | u | ⟨i, j⟩ | ⟨i, j, k⟩) (v | v | ⟨i', j'⟩ | ⟨i', j', k'⟩) <;>
    dsimp [B, adjacent] <;> infer_instance

/-- Multiply by the neighbor matrix of the four depth classes. -/
private def bStep (x : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![27 * x 1, x 0 + 9 * x 2, x 1 + 81 * x 3, x 2]

private theorem b_neighbor_sum (v : BVertex) (x : Fin 4 → ℕ) :
    (∑ w : B.neighborSet v, x (depth w)) = bStep x (depth v) := by
  rcases v with ⟨⟩ | i | ⟨i, j⟩ | ⟨i, j, k⟩
  · rw [← Fintype.sum_equiv rootNeighbors (fun _ => x 1) _ (fun _ => rfl)]
    simp [bStep, depth, Finset.sum_const]
  · rw [← Fintype.sum_equiv (firstNeighbors i)
      (Sum.elim (fun _ => x 0) (fun _ => x 2)) _ (by rintro (u | j) <;> rfl)]
    simp [Fintype.sum_sum_type, bStep, depth, Finset.sum_const]
  · rw [← Fintype.sum_equiv (secondNeighbors i j)
      (Sum.elim (fun _ => x 1) (fun _ => x 3)) _ (by rintro (u | k) <;> rfl)]
    simp [Fintype.sum_sum_type, bStep, depth, Finset.sum_const]
  · rw [← Fintype.sum_equiv (thirdNeighbors i j k) (fun _ => x 2) _ (fun _ => rfl)]
    simp [bStep, depth, Finset.sum_const]

/-- The number of neighbors of a vertex at each depth. -/
theorem b_neighbor_card (v : BVertex) (d : Fin 4) :
    Nat.card {w : B.neighborSet v // depth w = d} =
      (![![0, 27, 0, 0], ![1, 0, 9, 0], ![0, 1, 0, 81], ![0, 0, 1, 0]] :
        Fin 4 → Fin 4 → ℕ) (depth v) d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := b_neighbor_sum v (fun i => if i = d then 1 else 0)
  rw [Finset.sum_boole] at h
  simp only [Nat.cast_id] at h
  rw [h]
  rcases v with u | i | ⟨i, j⟩ | ⟨i, j, k⟩ <;> fin_cases d <;> simp [bStep, depth]

private theorem b_vertex_sum (x : Fin 4 → ℕ) :
    (∑ v : BVertex, x (depth v)) = x 0 + 27 * x 1 + 243 * x 2 + 19683 * x 3 := by
  simp [BVertex, Fintype.sum_sum_type, depth, Finset.sum_const, Nat.add_assoc]

private def bArms : ℕ → Fin 4 → ℕ
  | 0 => fun _ => 1
  | n + 1 => bStep (bArms n)

private theorem b_arm_card (n : ℕ) (v : BVertex) :
    Nat.card (Arm B n v) = bArms n (depth v) := by
  induction n generalizing v with
  | zero =>
    change Nat.card PUnit = 1
    exact Nat.card_unique
  | succ n ih =>
    rw [arm_succ]
    simp_rw [ih]
    exact b_neighbor_sum v (bArms n)

theorem hom_path_seven_b : homCount (pathGraph 7) B = 13953510522 := by
  rw [path_seven_count]
  simp_rw [b_arm_card]
  rw [b_vertex_sum]
  decide

theorem hom_attached_leaf_b : homCount attachedLeaf B = 13953243708 := by
  rw [attached_leaf_count]
  simp_rw [b_arm_card]
  rw [b_vertex_sum (fun d => bArms 2 d * (bArms 3 d * bArms 1 d))]
  decide

/-- The vertices of `P₄` split into endpoints and internal vertices. -/
private def p4Class (v : Fin 4) : Fin 2 :=
  if v = 0 ∨ v = 3 then 0 else 1

private def p4Step (x : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![x 1, x 0 + x 1]

private theorem p4_neighbor_sum (v : Fin 4) (x : Fin 2 → ℕ) :
    (∑ w : (pathGraph 4).neighborSet v, x (p4Class w)) = p4Step x (p4Class v) := by
  rw [← Finset.sum_subtype (Finset.univ.filter ((pathGraph 4).Adj v))
    (by
      intro w
      simp) (fun w => x (p4Class w)), Finset.sum_filter, Fin.sum_univ_four]
  fin_cases v <;> norm_num [pathGraph_adj, p4Class, p4Step, Fin.val_zero, Fin.val_one]
  exact Nat.add_comm _ _

private theorem p4_vertex_sum (x : Fin 2 → ℕ) :
    (∑ v : Fin 4, x (p4Class v)) = 2 * x 0 + 2 * x 1 := by
  rw [Fin.sum_univ_four]
  simp [p4Class]
  omega

private def p4Arms : ℕ → Fin 2 → ℕ
  | 0 => fun _ => 1
  | n + 1 => p4Step (p4Arms n)

private theorem p4_arm_card (n : ℕ) (v : Fin 4) :
    Nat.card (Arm (pathGraph 4) n v) = p4Arms n (p4Class v) := by
  induction n generalizing v with
  | zero =>
    change Nat.card PUnit = 1
    exact Nat.card_unique
  | succ n ih =>
    rw [arm_succ]
    simp_rw [ih]
    exact p4_neighbor_sum v (p4Arms n)

theorem hom_path_seven_p4 : homCount (pathGraph 7) (pathGraph 4) = 68 := by
  rw [path_seven_count]
  simp_rw [p4_arm_card]
  rw [p4_vertex_sum]
  decide

theorem hom_attached_leaf_p4 : homCount attachedLeaf (pathGraph 4) = 72 := by
  rw [attached_leaf_count]
  simp_rw [p4_arm_card]
  rw [p4_vertex_sum (fun d => p4Arms 2 d * (p4Arms 3 d * p4Arms 1 d))]
  decide

end D5.S3.Combinatorics.Graph.HoffmanLondon
