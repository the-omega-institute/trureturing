/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A gap in possible common core sizes for a nineteen-point shadow. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CoveredCommonMisses

/-! Combining the two common-miss bounds with the simultaneous extension structure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*}

private theorem least_pair (S : Finset V) (e : V → ℕ) (n : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e x ≤ e y ∧
      e x + (S.card - 1) * e y ≤ ∑ v ∈ S, e v := by
  classical
  obtain ⟨x, hx, mx⟩ := Finset.exists_min_image S e (Finset.card_pos.mp (by omega))
  have size := Finset.card_erase_of_mem hx
  obtain ⟨y, hy, my⟩ := Finset.exists_min_image (S.erase x) e (Finset.card_pos.mp (by omega))
  obtain ⟨ne, hs⟩ := Finset.mem_erase.mp hy
  refine ⟨x, hx, y, hs, ne.symm, mx y hs, ?_⟩
  have l : ∑ _v ∈ S.erase x, e y ≤ ∑ v ∈ S.erase x, e v := Finset.sum_le_sum my
  rw [Finset.sum_const, smul_eq_mul, size] at l
  exact (Nat.add_le_add_left l _).trans_eq (Finset.add_sum_erase S e hx)

private theorem product_floor (a b m : ℕ) (ab : a ≤ b) (p : m ≤ a * b) :
    (1 ≤ m → 1 ≤ a) ∧ (2 ≤ m → 2 ≤ b) ∧ (3 ≤ m → 3 ≤ b ∨ 2 ≤ a) ∧
    (4 ≤ m → 4 ≤ b ∨ 2 ≤ a) ∧ (5 ≤ m → 3 ≤ b ∧ (5 ≤ b ∨ 2 ≤ a)) := by
  have z : a = 0 → m = 0 := fun h => by simpa [h] using p
  have o : a = 1 → m ≤ b := fun h => by simpa [h] using p
  have t : b ≤ 2 → m ≤ 4 := fun h => p.trans (Nat.mul_le_mul (ab.trans h) h)
  omega

private theorem gap_arithmetic (h a b u v q : ℕ) (lo : 3 ≤ h) (hi : h ≤ 7)
    (ab : a ≤ b) (uv : u ≤ v) (pc : 10 + h ≤ 12 + a * b)
    (pt : 19 - h ≤ 12 + u * v)
    (cost : a + (10 - h - 1) * b + (u + (h - 1) * v) + h * q ≤ 14) :
    q = 0 ∧ 2 + u < 10 - h ∧
      ((2 + v < 10 - h ∧ 12 + u * v < 19 - h + 1) ∨ (u = 0 ∧ 12 < 19 - h + 1)) := by
  obtain ⟨a1, b2, c3, c4, c5⟩ := product_floor a b (h - 2) ab (by omega)
  obtain ⟨u1, v2, t3, t4, t5⟩ := product_floor u v (7 - h) uv (by omega)
  have lim : v ≤ 2 → u * v ≤ 4 := fun l => Nat.mul_le_mul (uv.trans l) l
  have low : v ≤ 1 → u * v ≤ 1 := fun l => Nat.mul_le_mul (uv.trans l) l
  have cases : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

variable [Fintype V] [DecidableEq V]

theorem packing_core_size_gap (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (C T Q R : Finset V) (h : ℕ)
    (nc : C.card + h = 10) (nt : T.card = h) (nq : Q.card = h) (nr : R.card + h = 9)
    (ct : Disjoint C T) (cq : Disjoint (C ∪ T) Q) (cr : Disjoint (C ∪ T) R)
    (qr : Disjoint Q R)
    (mc : ∀ x ∈ C, ∀ y ∈ (C ∪ T) ∪ Q, ¬ (packedGraph B W).Adj x y)
    (mt : ∀ x ∈ T, ∀ y ∈ (C ∪ T) ∪ R, ¬ (packedGraph B W).Adj x y)
    (e : V → ℕ) (rep : ∀ x ∈ (C ∪ T) ∪ Q, (B.filter fun i => x ∈ W i).card + e x = 10)
    (budget : (∑ x ∈ C, e x) + (∑ x ∈ T, e x) + (∑ x ∈ Q, e x) ≤ 14) :
    C.card ≤ 2 ∨ 8 ≤ C.card := by
  classical
  by_contra! bad
  have lo : 3 ≤ h := by omega
  have hi : h ≤ 7 := by omega
  let U := (C ∪ T) ∪ Q
  let A := (C ∪ T) ∪ R
  have nu : U.card = 10 + h := by
    unfold U
    rw [Finset.card_union_of_disjoint cq, Finset.card_union_of_disjoint ct]
    omega
  have na : A.card = 19 - h := by
    unfold A
    rw [Finset.card_union_of_disjoint cr, Finset.card_union_of_disjoint ct]
    omega
  have cu : C ⊆ U := fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ i)
  have tu : T ⊆ U := fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)
  have ta : T ⊆ A := fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)
  obtain ⟨a, ha, b, hb, ab, lab, sc⟩ := least_pair C e (by omega)
  obtain ⟨u, hu, v, hv', uv, luv, st⟩ := least_pair T e (by omega)
  obtain ⟨q, hq, mq⟩ := Finset.exists_min_image Q e (Finset.card_pos.mp (by omega))
  have sq : ∑ _x ∈ Q, e q ≤ ∑ x ∈ Q, e x := Finset.sum_le_sum mq
  rw [Finset.sum_const, smul_eq_mul, nq] at sq
  have pc := packedGraph_common_misses_112 hv B W hk hl a b ab (mc a ha b (cu hb))
    U (fun z hz => ⟨mc a ha z hz, mc b hb z hz⟩) _ _ (rep a (cu ha)) (rep b (cu hb))
  have pt := packedGraph_common_misses_112 hv B W hk hl u v uv (mt u hu v (ta hv'))
    A (fun z hz => ⟨mt u hu z hz, mt v hv' z hz⟩) _ _ (rep u (tu hu)) (rep v (tu hv'))
  rw [nu] at pc
  rw [na] at pt
  rw [show C.card = 10 - h by omega] at sc
  rw [nt] at st
  obtain ⟨zero, small, cases⟩ := gap_arithmetic h (e a) (e b) (e u) (e v) (e q)
    lo hi lab luv pc pt (by omega)
  have qu : q ∈ U := Finset.mem_union_right _ hq
  have qa : q ∉ A := by
    intro k
    exact (Finset.mem_union.mp k).elim
      (fun i => Finset.disjoint_left.mp cq i hq) (Finset.disjoint_left.mp qr hq)
  have cross (t : V) (ht : t ∈ T) (l : 2 + e t < 10 - h) :
      ¬ (packedGraph B W).Adj t q := by
    intro edge
    have bound := packedGraph_covered_misses_112 hv B W hk hl t q edge C
      (fun x hx => ⟨mt t ht x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
        fun k => mc x hx q qu k.symm⟩) _ _ (rep t (tu ht)) (rep q qu)
    rw [zero, Nat.mul_zero] at bound
    omega
  have miss (t : V) (ht : t ∈ T) (l : 2 + e t < 10 - h) :
      ∀ z ∈ insert q A, ¬ (packedGraph B W).Adj t z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | k
    · exact cross t ht l
    exact mt t ht z k
  have plus := Finset.card_insert_of_notMem qa
  rcases cases with ⟨sv, high⟩ | ⟨light, high⟩
  · have bound := packedGraph_common_misses_112 hv B W hk hl u v uv (mt u hu v (ta hv'))
      (insert q A) (fun z hz => ⟨miss u hu small z hz, miss v hv' sv z hz⟩)
      _ _ (rep u (tu hu)) (rep v (tu hv'))
    omega
  · let X := (packedGraph B W).neighborFinset u
    have dx : Disjoint (insert q A) X := Finset.disjoint_left.mpr fun z hz k =>
      miss u hu small z hz (by simpa only [X, SimpleGraph.mem_neighborFinset] using k)
    have size := Finset.card_le_univ (insert q A ∪ X)
    rw [Finset.card_union_of_disjoint dx, hv] at size
    have deg : X.card = (11 - 1) * (B.filter fun i => u ∈ W i).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (packedGraph_degree B W 11 hk hl u)
    have ru := rep u (tu hu)
    omega

end CPECCBridge
