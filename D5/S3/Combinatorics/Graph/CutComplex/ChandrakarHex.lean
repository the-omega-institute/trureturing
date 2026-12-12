/- GID: D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/ChandrakarHex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shellability of the four-cut complexes of Chandrakar's labelled hexagonal grids. -/

import D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling

/-!
# Four-cut shellability of Chandrakar's labelled hexagonal grids

The graph uses the one-based labels and four edge families of Definition 2.1
in Chandrakar, arXiv:2512.21755v3. The final theorem settles the case
of four deleted vertices in Question 5.1 for every positive grid size.
-/

set_option autoImplicit false

namespace ChandrakarHex

private abbrev q (m n : ℕ) : ℕ := n + m * n
private abbrev half (m n : ℕ) : ℕ := m + q m n
abbrev Vertex (m n : ℕ) := Fin (2 * m + 2 * n + 2 * m * n)

private def label {N : ℕ} (v : Fin N) : ℕ := v.val + 1

/-- Definition 2.1 uses the labels from one through the vertex count. -/
private def labelEquiv (m n : ℕ) :
    Vertex m n ≃ {i : ℕ // 1 ≤ i ∧ i ≤ 2 * m + 2 * n + 2 * m * n} where
  toFun v := ⟨label v, Nat.succ_le_succ (Nat.zero_le v.val), v.isLt⟩
  invFun i := ⟨i.val - 1, by have := i.property; omega⟩
  left_inv v := by apply Fin.ext; simp [label]
  right_inv i := by apply Subtype.ext; have := i.property; simp only [label]; omega

/-- The four edge families of Definition 2.1, oriented from the smaller label. -/
private def Forward (m n i j : ℕ) : Prop :=
  (1 ≤ i ∧ (i ≤ m ∨ q m n + 1 ≤ i ∧ i ≤ half m n) ∧ j = i + half m n) ∨
  (m + 1 ≤ i ∧ i ≤ half m n ∧ j = i + q m n) ∨
  (1 ≤ i ∧ i ≤ half m n - 1 ∧ j = i + half m n + 1) ∨
  (∃ k : Fin n, 1 ≤ k.val ∧ k.val * (m + 1) ≤ i ∧
    i ≤ k.val * (m + 1) + m - 1 ∧ j = i + half m n + 2)

private instance (m n i j : ℕ) : Decidable (Forward m n i j) := by
  unfold Forward
  infer_instance

private theorem fourth_bounds {m n i : ℕ} {k : Fin n} (hk : 1 ≤ k.val)
    (hlo : k.val * (m + 1) ≤ i) (hhi : i ≤ k.val * (m + 1) + m - 1) :
    m + 1 ≤ i ∧ i + 2 ≤ q m n := by
  have lower := Nat.mul_le_mul_right (m + 1) hk
  have upper := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt k.isLt)
  have total : n * (m + 1) = q m n := by
    simp [q, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [Nat.one_mul] at lower
  change (k.val + 1) * (m + 1) ≤ n * (m + 1) at upper
  rw [Nat.add_mul, Nat.one_mul, total] at upper
  omega

/-- Bounds and offsets used by both graph arguments. -/
private theorem edge_cases {m n i j : ℕ} (e : Forward m n i j) :
    (1 ≤ i ∧ (i ≤ m ∨ q m n + 1 ≤ i) ∧ i ≤ half m n ∧ j = i + half m n) ∨
    (m + 1 ≤ i ∧ i ≤ half m n ∧ j = i + q m n) ∨
    (1 ≤ i ∧ i + 1 ≤ half m n ∧ j = i + half m n + 1) ∨
    (m + 1 ≤ i ∧ i + 2 ≤ q m n ∧ j = i + half m n + 2) := by
  rcases e with ⟨hi, hr, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hlo, hhi, rfl⟩ |
    ⟨k, hk, hlo, hhi, rfl⟩
  · left
    rcases hr with hl | ⟨hl, hh⟩
    · exact ⟨hi, Or.inl hl, by dsimp [half]; omega, rfl⟩
    · exact ⟨hi, Or.inr hl, hh, rfl⟩
  · exact Or.inr (Or.inl ⟨hlo, hhi, rfl⟩)
  · right; right; left
    exact ⟨hlo, by omega, rfl⟩
  · obtain ⟨hl, hh⟩ := fourth_bounds hk hlo hhi
    exact Or.inr (Or.inr (Or.inr ⟨hl, hh, rfl⟩))

private theorem edge_sides {m n i j : ℕ} (e : Forward m n i j) :
    i ≤ half m n ∧ half m n < j := by
  have h := edge_cases e
  dsimp [half] at h ⊢
  omega

/-- The graph in Definition 2.1 on the one-based labels supplied by `label`. -/
def hex (m n : ℕ) : SimpleGraph (Vertex m n) where
  Adj u v := Forward m n (label u) (label v) ∨ Forward m n (label v) (label u)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := by
    constructor
    intro v e
    have h := edge_sides (e.elim id id)
    omega

private theorem adj_iff {m n : ℕ} (u v : Vertex m n) :
    (hex m n).Adj u v ↔
      Forward m n (label u) (label v) ∨ Forward m n (label v) (label u) := Iff.rfl

instance (m n : ℕ) : DecidableRel (hex m n).Adj := by
  intro u v
  change Decidable (Forward m n (label u) (label v) ∨ Forward m n (label v) (label u))
  infer_instance

private theorem forward_of_left {m n : ℕ} {u v : Vertex m n}
    (hu : label u ≤ half m n) (e : (hex m n).Adj u v) :
    Forward m n (label u) (label v) := by
  rcases (adj_iff u v).mp e with h | h
  · exact h
  · exact ((Nat.not_lt_of_ge hu) (edge_sides h).2).elim

private theorem forward_of_right {m n : ℕ} {u v : Vertex m n}
    (hu : half m n < label u) (e : (hex m n).Adj u v) :
    Forward m n (label v) (label u) := by
  rcases (adj_iff u v).mp e with h | h
  · exact ((Nat.not_le_of_gt hu) (edge_sides h).1).elim
  · exact h

private theorem degree_le_of_neighbor_labels {m n : ℕ} (u : Vertex m n)
    (a b c : ℕ) (h : ∀ v, (hex m n).Adj u v → label v = a ∨ label v = b ∨ label v = c) :
    (hex m n).degree u ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (s := (hex m n).neighborFinset u)
    (t := {a, b, c}) label ?_ ?_).trans Finset.card_le_three
  · intro v hv
    change label v ∈ ({a, b, c} : Finset ℕ)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      h v (((hex m n).mem_neighborFinset u v).mp hv)
  · intro v _ w _ hvw
    apply Fin.ext
    dsimp [label] at hvw
    omega

private theorem degree_le_three {m n : ℕ} (u : Vertex m n) : (hex m n).degree u ≤ 3 := by
  by_cases hu : label u ≤ half m n
  · by_cases h1 : label u ≤ m ∨ q m n + 1 ≤ label u
    · apply degree_le_of_neighbor_labels u
        (label u + half m n) (label u + q m n) (label u + half m n + 1)
      intro v e
      have h := edge_cases (forward_of_left hu e)
      omega
    · apply degree_le_of_neighbor_labels u
        (label u + q m n) (label u + half m n + 1) (label u + half m n + 2)
      intro v e
      have h := edge_cases (forward_of_left hu e)
      omega
  · by_cases h1 : label u ≤ half m n + m ∨ half m n + q m n < label u
    · apply degree_le_of_neighbor_labels u
        (label u - half m n) (label u - q m n) (label u - (half m n + 1))
      intro v e
      have h := edge_cases (forward_of_right (Nat.lt_of_not_ge hu) e)
      omega
    · apply degree_le_of_neighbor_labels u
        (label u - q m n) (label u - (half m n + 1)) (label u - (half m n + 2))
      intro v e
      have h := edge_cases (forward_of_right (Nat.lt_of_not_ge hu) e)
      omega

private theorem maxDegree_le_three (m n : ℕ) : (hex m n).maxDegree ≤ 3 :=
  (hex m n).maxDegree_le_of_forall_degree_le 3 degree_le_three

set_option maxHeartbeats 1000000 in
private theorem ordered_no_rectangle {m n i i' j j' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hi : i < i') (hj : j < j') (eij : Forward m n i j) (eij' : Forward m n i j')
    (ei'j : Forward m n i' j) (ei'j' : Forward m n i' j') : False := by
  have hq : m + 1 ≤ q m n := by
    have h := Nat.mul_le_mul_left m hn
    simp only [Nat.mul_one] at h
    dsimp [q]
    omega
  have h₁ := edge_cases eij
  have h₂ := edge_cases eij'
  have h₃ := edge_cases ei'j
  have h₄ := edge_cases ei'j'
  clear eij eij' ei'j ei'j'
  dsimp [half] at h₁ h₂ h₃ h₄
  omega

private theorem no_rectangle {m n i i' j j' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hi : i ≠ i') (hj : j ≠ j') (eij : Forward m n i j) (eij' : Forward m n i j')
    (ei'j : Forward m n i' j) (ei'j' : Forward m n i' j') : False := by
  rcases lt_or_gt_of_ne hi with hi | hi <;> rcases lt_or_gt_of_ne hj with hj | hj
  · exact ordered_no_rectangle hm hn hi hj eij eij' ei'j ei'j'
  · exact ordered_no_rectangle hm hn hi hj eij' eij ei'j' ei'j
  · exact ordered_no_rectangle hm hn hi hj ei'j ei'j' eij eij'
  · exact ordered_no_rectangle hm hn hi hj ei'j' ei'j eij' eij

private theorem noFourCycle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HexFour.NoFourCycle (hex m n) := by
  intro w x a b hwx hab hwa hxa hwb hxb
  have hwx' : label w ≠ label x := fun h => hwx (by
    apply (labelEquiv m n).injective
    exact Subtype.ext h)
  have hab' : label a ≠ label b := fun h => hab (by
    apply (labelEquiv m n).injective
    exact Subtype.ext h)
  rcases (adj_iff w a).mp hwa with ewa | eaw
  · have ewb := forward_of_left (edge_sides ewa).1 hwb
    have exa := forward_of_right (edge_sides ewa).2 hxa.symm
    have exb := forward_of_left (edge_sides exa).1 hxb
    exact no_rectangle hm hn hwx' hab' ewa ewb exa exb
  · have ebw := forward_of_right (edge_sides eaw).2 hwb
    have eax := forward_of_left (edge_sides eaw).1 hxa.symm
    have ebx := forward_of_right (edge_sides eax).2 hxb
    exact no_rectangle hm hn hab' hwx' eaw eax ebw ebx

theorem hasCutShelling_four {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HexFour.HasCutShelling (hex m n) 4 :=
  HexFour.hasCutShelling_four_of_maxDegree_le_three (hex m n)
    (maxDegree_le_three m n) (noFourCycle hm hn)

end ChandrakarHex
