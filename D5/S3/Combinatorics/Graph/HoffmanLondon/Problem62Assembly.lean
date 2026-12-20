/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A finite target settles Galvin et al., Problem 6.2, with cutoffs 7 and 115. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.SevenCounts
import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal
import Mathlib.Tactic.NormNum

/-! The disjoint target and the two cutoffs in Galvin et al., Problem 6.2. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph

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
  rw [problem62Target_count (connected_pathGraph_add_one 6),
    problem62Target_count attachedLeaf_isTree.connected, Nat.card_fin,
    hom_path_seven_b, hom_attached_leaf_b, hom_path_seven_p4, hom_attached_leaf_p4]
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
