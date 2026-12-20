/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A finite target settles Galvin et al., Problem 6.2, with cutoffs 7 and 115. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.SevenVertices
import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal
import Mathlib.Tactic.NormNum

/-! The disjoint target and the two cutoffs in Galvin et al., Problem 6.2. -/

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

abbrev problem62Scale : ℕ := 39908

abbrev problem62Copies : ℕ := 5 * problem62Scale ^ 7

abbrev Problem62Vertex :=
  (Fin problem62Copies × BVertex) ⊕ (Fin 4 × Fin problem62Scale)

/-- The disjoint union of copies of `B` and an independent blowup of the four-vertex path. -/
def problem62Target : SimpleGraph Problem62Vertex :=
  copies B (Fin problem62Copies) ⊕g blowup (pathGraph 4) (Fin problem62Scale)

/-- The two summands contribute a copy factor and a per-vertex lift factor, respectively. -/
theorem problem62Target_count {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    homCount G problem62Target =
      problem62Copies * homCount G B +
        problem62Scale ^ Nat.card V * homCount G (pathGraph 4) := by
  rw [problem62Target, homCount_sum hG, homCount_copies hG, homCount_blowup]
  simp only [Nat.card_fin]

/-- The exact order-seven excess over the attached-leaf tree. -/
theorem problem62Target_seven_gap :
    homCount (pathGraph 7) problem62Target =
      homCount attachedLeaf problem62Target + 1334066 * problem62Scale ^ 7 := by
  have hPB : homCount (pathGraph 7) B = 13953510522 := by
    rw [path_seven_count]
    simp_rw [b_arm_card]
    rw [b_vertex_sum]
    decide
  have hEB : homCount attachedLeaf B = 13953243708 := by
    rw [attached_leaf_count]
    simp_rw [b_arm_card]
    rw [b_vertex_sum (fun d => bArms 2 d * (bArms 3 d * bArms 1 d))]
    decide
  have hP4 : homCount (pathGraph 7) (pathGraph 4) = 68 := by
    rw [path_seven_count]
    simp_rw [p4_arm_card]
    rw [p4_vertex_sum]
    decide
  have hE4 : homCount attachedLeaf (pathGraph 4) = 72 := by
    rw [attached_leaf_count]
    simp_rw [p4_arm_card]
    rw [p4_vertex_sum (fun d => p4Arms 2 d * (p4Arms 3 d * p4Arms 1 d))]
    decide
  rw [problem62Target_count (connected_pathGraph_add_one 6),
    problem62Target_count attachedLeaf_isTree.connected, Nat.card_fin,
    hPB, hEB, hP4, hE4]
  norm_num [problem62Copies, problem62Scale]

theorem problem62Target_seven_violation :
    homCount attachedLeaf problem62Target < homCount (pathGraph 7) problem62Target := by
  rw [problem62Target_seven_gap]
  exact Nat.lt_add_of_pos_right (by decide)

/-- At the cutoff, one additional map into the four-vertex path outweighs the
entire contribution of copies of `B` to the source path. -/
private theorem problem62Target_lt_of_pathFour_lt {n : ℕ} (hn : 115 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (hP4 : homCount (pathGraph n) (pathGraph 4) < homCount T (pathGraph 4)) :
    homCount (pathGraph n) problem62Target < homCount T problem62Target := by
  have hPath : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hMaps : homCount (pathGraph n) B ≤ 19954 ^ n := by
    simpa only [b_card, Nat.card_fin] using homCount_le (pathGraph n) B
  have hCopies : problem62Copies < 2 ^ n :=
    (show problem62Copies < 2 ^ 115 by norm_num [problem62Copies, problem62Scale]).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
  have hScale : problem62Scale ^ n = 2 ^ n * 19954 ^ n := by
    change (2 * 19954 : ℕ) ^ n = _
    exact mul_pow 2 19954 n
  have hBlowup : problem62Copies * homCount (pathGraph n) B < problem62Scale ^ n := by
    rw [hScale]
    exact (Nat.mul_le_mul_left _ hMaps).trans_lt
      (Nat.mul_lt_mul_of_pos_right hCopies (pow_pos (by decide) _))
  have hGap :
      homCount (pathGraph n) (pathGraph 4) + 1 ≤ homCount T (pathGraph 4) := hP4
  simp only [problem62Target_count hPath, problem62Target_count hT.connected, Nat.card_fin]
  calc
    problem62Copies * homCount (pathGraph n) B +
        problem62Scale ^ n * homCount (pathGraph n) (pathGraph 4) <
        problem62Scale ^ n + problem62Scale ^ n * homCount (pathGraph n) (pathGraph 4) :=
      Nat.add_lt_add_right hBlowup _
    _ = problem62Scale ^ n * (homCount (pathGraph n) (pathGraph 4) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ problem62Scale ^ n * homCount T (pathGraph 4) := Nat.mul_le_mul_left _ hGap
    _ ≤ problem62Copies * homCount T B + problem62Scale ^ n * homCount T (pathGraph 4) :=
      Nat.le_add_left _ _

/-- A relabeled path contributes exactly the same number of homomorphisms. -/
private theorem problem62Target_eq_of_path_iso {n : ℕ} {T : SimpleGraph (Fin n)}
    (e : T ≃g pathGraph n) :
    homCount (pathGraph n) problem62Target = homCount T problem62Target :=
  (Nat.card_congr (e.homCongr (Iso.refl (G := problem62Target)))).symm

/-- The path minimizes the count at every order at or above the cutoff. -/
theorem problem62Target_eventual {n : ℕ} (hn : 115 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    homCount (pathGraph n) problem62Target ≤ homCount T problem62Target := by
  by_cases hIso : Nonempty (T ≃g pathGraph n)
  · obtain ⟨e⟩ := hIso
    exact (problem62Target_eq_of_path_iso e).le
  · let comparison (m : ℕ) :=
      (¬ Nonempty (T ≃g pathGraph m)) →
        homCount (pathGraph m) (pathGraph 4) < homCount T (pathGraph 4)
    have strict : comparison (Nat.card (Fin n)) :=
      homCount_pathFour_lt_of_not_iso_pathGraph T hT
    rw [Nat.card_fin] at strict
    exact (problem62Target_lt_of_pathFour_lt hn hT (strict hIso)).le

/-- Galvin et al., Problem 6.2. The finite target above witnesses the claim with
`α = 7` and `β = 115`. Trees of order `n` are labeled by `Fin n`. -/
theorem problem62 :
    ∃ (V : Type) (_ : Finite V) (H : SimpleGraph V) (α β : ℕ),
      α < β ∧
      (∃ T : SimpleGraph (Fin α), T.IsTree ∧ homCount T H < homCount (pathGraph α) H) ∧
      (∀ (n : ℕ), β ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
        homCount (pathGraph n) H ≤ homCount T H) := by
  refine ⟨Problem62Vertex, inferInstance, problem62Target, 7, 115, by decide,
    ⟨attachedLeaf, attachedLeaf_isTree, problem62Target_seven_violation⟩, ?_⟩
  intro n hn T hT
  exact problem62Target_eventual hn hT

end D5.S3.Combinatorics.Graph.HoffmanLondon
