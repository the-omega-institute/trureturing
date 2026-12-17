/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two uncovered ten-sets cannot meet in three through seven points. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CoveredCommonMisses

/-! Distances between ten-cliques in the complement of a linear packing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*}

private theorem common_cost (C : Finset V) (e : V → ℕ) (d : ℕ)
    (lo : 3 ≤ d) (hi : d ≤ 7) (nc : C.card + d = 10)
    (p : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 10 + d ≤ 12 + e x * e y) :
    7 ≤ ∑ x ∈ C, e x ∧ (4 ≤ d → 8 ≤ ∑ x ∈ C, e x) := by
  classical
  obtain ⟨x, hx, mx⟩ := Finset.exists_min_image C e (Finset.card_pos.mp (by omega))
  have n := Finset.card_erase_of_mem hx
  obtain ⟨y, hy, my⟩ := Finset.exists_min_image (C.erase x) e (Finset.card_pos.mp (by omega))
  obtain ⟨ne, yc⟩ := Finset.mem_erase.mp hy
  have lim := p x hx y yc ne.symm
  have xy := mx y yc
  have s : ∑ _i ∈ C.erase x, e y ≤ ∑ i ∈ C.erase x, e i := Finset.sum_le_sum my
  rw [Finset.sum_const, smul_eq_mul, n, show C.card = 10 - d by omega] at s
  have total : e x + (10 - d - 1) * e y ≤ ∑ i ∈ C, e i :=
    (Nat.add_le_add_left s _).trans_eq (Finset.add_sum_erase C e hx)
  have z : 1 ≤ e x := by
    by_contra! h0
    have h : e x = 0 := by omega
    rw [h, zero_mul] at lim
    omega
  have o : e x = 1 → 10 + d ≤ 12 + e y := by
    intro h
    simpa [h] using lim
  have t : e y ≤ 2 → e x * e y ≤ 4 := fun l => Nat.mul_le_mul (xy.trans l) l
  have cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

variable [Fintype V] [DecidableEq V]

private theorem cost_across (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (maximal : ∀ A : Finset V, A.card = 11 → ∃ x ∈ A, ∃ y ∈ A, (packedGraph B W).Adj x y)
    (C Y : Finset V) (y3 : 3 ≤ Y.card) (y7 : Y.card ≤ 7) (n : C.card + Y.card = 10)
    (dis : Disjoint C Y)
    (miss : ∀ v ∈ C ∪ Y, ∀ w ∈ C ∪ Y, ¬ (packedGraph B W).Adj v w)
    (x : V) (out : x ∉ C ∪ Y) (xc : ∀ z ∈ C, ¬ (packedGraph B W).Adj x z)
    (e : V → ℕ) (rx : (B.filter fun i => x ∈ W i).card + e x = 10)
    (rep : ∀ y ∈ Y, (B.filter fun i => y ∈ W i).card + e y = 10) :
    (e x = 0 → 7 ≤ ∑ y ∈ Y, e y) ∧
    ((∀ y ∈ Y, 1 ≤ e y) → Y.card = 3 →
      (e x = 0 → 8 ≤ ∑ y ∈ Y, e y) ∧ (e x = 1 → 4 ≤ ∑ y ∈ Y, e y)) := by
  classical
  let G := packedGraph B W
  let L := Y.filter fun y => G.Adj x y
  let M := (C ∪ Y) \ L
  have sub : L ⊆ Y := Finset.filter_subset _ _
  have ls : L ⊆ C ∪ Y := fun _ h => Finset.mem_union_right _ (sub h)
  have card : (C ∪ Y).card = 10 := (Finset.card_union_of_disjoint dis).trans n
  have pos : L.Nonempty := by
    have push (v : V) (h : v ∈ C ∪ Y) (k : G.Adj x v) : L.Nonempty := by
      rcases Finset.mem_union.mp h with i | i
      · exact (xc v i k).elim
      exact ⟨v, Finset.mem_filter.mpr ⟨i, k⟩⟩
    obtain ⟨u, hu, v, hv', edge⟩ := maximal (insert x (C ∪ Y))
      (by rw [Finset.card_insert_of_notMem out, card])
    rcases Finset.mem_insert.mp hu with rfl | inside
    · rcases Finset.mem_insert.mp hv' with rfl | hv'
      · exact (edge.ne rfl).elim
      · exact push _ hv' edge
    rcases Finset.mem_insert.mp hv' with eq | other
    · exact push u inside (eq ▸ edge.symm)
    exact (miss u inside v other edge).elim
  have m : M.card + L.card = 10 := (Finset.card_sdiff_add_card_eq_card ls).trans card
  have cost (y : V) (hy : y ∈ L) : M.card ≤ 2 + e x + e y + e x * e y := by
    apply packedGraph_covered_misses_112 hv B W hk hl x y (Finset.mem_filter.mp hy).2 M
      _ _ _ rx (rep y (sub hy))
    intro z hz
    obtain ⟨i, j⟩ := Finset.mem_sdiff.mp hz
    refine ⟨?_, miss y (ls hy) z i⟩
    intro k
    rcases Finset.mem_union.mp i with h | h
    · exact xc z h k
    exact j (Finset.mem_filter.mpr ⟨h, k⟩)
  have l := Finset.card_pos.mpr pos
  have r := Finset.card_le_card sub
  have split := Finset.sum_sdiff sub (f := e)
  have extra (p : ∀ y ∈ Y, 1 ≤ e y) : Y.card - L.card ≤ ∑ y ∈ Y \ L, e y := by
    have h : ∑ _y ∈ Y \ L, (1 : ℕ) ≤ ∑ y ∈ Y \ L, e y :=
      Finset.sum_le_sum fun y hy => p y (Finset.mem_sdiff.mp hy).1
    simpa [Finset.card_sdiff_of_subset sub] using h
  have light (z : e x = 0) : L.card * (8 - L.card) ≤ ∑ y ∈ L, e y := by
    have h : ∑ _y ∈ L, (8 - L.card) ≤ ∑ y ∈ L, e y := by
      apply Finset.sum_le_sum
      intro y hy
      have c := cost y hy
      rw [z, zero_mul] at c
      omega
    simpa only [Finset.sum_const, smul_eq_mul] using h
  constructor
  · intro z
    have h := light z
    have k : 7 ≤ L.card * (8 - L.card) := by
      have a : L.card = 1 ∨ L.card = 2 ∨ L.card = 3 ∨ L.card = 4 ∨
          L.card = 5 ∨ L.card = 6 ∨ L.card = 7 := by omega
      rcases a with h | h | h | h | h | h | h <;> rw [h] <;> decide
    omega
  intro p ny
  have a := extra p
  constructor
  · intro z
    have h := light z
    have k : L.card = 1 ∨ L.card = 2 ∨ L.card = 3 := by omega
    rcases k with k | k | k <;> rw [k] at h <;> omega
  intro z
  have h : ∑ _y ∈ L, (2 : ℕ) ≤ ∑ y ∈ L, e y := by
    apply Finset.sum_le_sum
    intro y hy
    have c := cost y hy
    rw [z, one_mul] at c
    omega
  rw [Finset.sum_const, smul_eq_mul] at h
  omega

theorem packing_ten_clique_distance_gap (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (maximal : ∀ A : Finset V, A.card = 11 → ∃ x ∈ A, ∃ y ∈ A, (packedGraph B W).Adj x y)
    (C X Y : Finset V) (cx : Disjoint C X) (cy : Disjoint C Y) (xy : Disjoint X Y)
    (nx : C.card + X.card = 10) (ny : C.card + Y.card = 10)
    (mx : ∀ v ∈ C ∪ X, ∀ w ∈ C ∪ X, ¬ (packedGraph B W).Adj v w)
    (my : ∀ v ∈ C ∪ Y, ∀ w ∈ C ∪ Y, ¬ (packedGraph B W).Adj v w)
    (e : V → ℕ) (rep : ∀ v ∈ (C ∪ X) ∪ Y, (B.filter fun i => v ∈ W i).card + e v = 10)
    (budget : (∑ v ∈ C, e v) + (∑ v ∈ X, e v) + (∑ v ∈ Y, e v) ≤ 14) :
    C.card ≤ 2 ∨ 8 ≤ C.card := by
  by_contra! bad
  have x3 : 3 ≤ X.card := by omega
  have x7 : X.card ≤ 7 := by omega
  have y3 : 3 ≤ Y.card := by omega
  have y7 : Y.card ≤ 7 := by omega
  have rc (x : V) (h : x ∈ C) := rep x (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have rx (x : V) (h : x ∈ X) := rep x (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have ry (y : V) (h : y ∈ Y) := rep y (Finset.mem_union_right _ h)
  have miss (x : V) (h : x ∈ C) (v : V) (k : v ∈ (C ∪ X) ∪ Y) :
      ¬ (packedGraph B W).Adj x v := by
    rcases Finset.mem_union.mp k with i | i
    · exact mx x (Finset.mem_union_left _ h) v i
    exact my x (Finset.mem_union_left _ h) v (Finset.mem_union_right _ i)
  obtain ⟨base, more⟩ := common_cost C e X.card x3 x7 nx (by
    intro x hx y hy ne
    have z := packedGraph_common_misses_112 hv B W hk hl x y ne
      (mx x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
      ((C ∪ X) ∪ Y) (fun v k => ⟨miss x hx v k, miss y hy v k⟩) _ _ (rc x hx) (rc y hy)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨cy, xy⟩),
      Finset.card_union_of_disjoint cx] at z
    omega)
  obtain ⟨x, hx, lx⟩ := Finset.exists_min_image X e (Finset.card_pos.mp (by omega))
  obtain ⟨y, hy, ly⟩ := Finset.exists_min_image Y e (Finset.card_pos.mp (by omega))
  have xo : x ∉ C ∪ Y := fun k => (Finset.mem_union.mp k).elim
    (fun i => Finset.disjoint_left.mp cx i hx) (Finset.disjoint_left.mp xy hx)
  have yo : y ∉ C ∪ X := fun k => (Finset.mem_union.mp k).elim
    (fun i => Finset.disjoint_left.mp cy i hy) (fun i => Finset.disjoint_left.mp xy i hy)
  obtain ⟨ax, bx⟩ := cost_across hv B W hk hl maximal C Y y3 y7 ny cy my x xo
    (fun z hz => mx x (Finset.mem_union_right _ hx) z (Finset.mem_union_left _ hz)) e (rx x hx) ry
  obtain ⟨ay, by'⟩ := cost_across hv B W hk hl maximal C X x3 x7 nx cx mx y yo
    (fun z hz => my y (Finset.mem_union_right _ hy) z (Finset.mem_union_left _ hz)) e (ry y hy) rx
  have sx : ∑ _v ∈ X, e x ≤ ∑ v ∈ X, e v := Finset.sum_le_sum lx
  have sy : ∑ _v ∈ Y, e y ≤ ∑ v ∈ Y, e v := Finset.sum_le_sum ly
  rw [Finset.sum_const, smul_eq_mul] at sx sy
  have px (l : 1 ≤ e x) : ∀ v ∈ X, 1 ≤ e v := fun v h => l.trans (lx v h)
  have py (l : 1 ≤ e y) : ∀ v ∈ Y, 1 ≤ e v := fun v h => l.trans (ly v h)
  by_cases d : X.card = 3
  · have dy : Y.card = 3 := by omega
    rw [d] at sx
    rw [dy] at sy
    by_cases u : e x = 0
    · have t := (bx (py (by omega)) dy).1 u
      omega
    obtain ⟨k, l⟩ := by' (px (by omega)) d
    have m := (bx (py (by omega)) dy).2
    omega
  have t := more (by omega)
  have p := Nat.mul_le_mul (show 4 ≤ X.card by omega) (show 1 ≤ e x by omega)
  have q := Nat.mul_le_mul (show 4 ≤ Y.card by omega) (show 1 ≤ e y by omega)
  omega

end CPECCBridge
