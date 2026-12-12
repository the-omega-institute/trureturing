/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dense-meeting and coordinate symmetry reduction for arbitrary legal deterministic tables in one parity class. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
import Mathlib.Data.List.GetD

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

open RendezvousClassicalFiber RendezvousClassicalSearch Finset
open scoped BigOperators

private def indices : List V := List.finRange 16

private def xor (c x : V) : V := Fin.ofNat 16 (c.val ^^^ x.val)

private theorem xor_inv : ∀ c x : V, xor c (xor c x) = x := by decide
private theorem xor_center : ∀ c : V, xor c c = 0 := by decide
private theorem xor_adj : ∀ c x y : V, adjacent (xor c x) (xor c y) = adjacent x y := by
  decide

private def translate (c : V) : V ≃ V where
  toFun := xor c
  invFun := xor c
  left_inv := xor_inv c
  right_inv := xor_inv c

private theorem legal_congr (π : V ≃ V)
    (hπ : ∀ x y, adjacent (π x) (π y) = adjacent x y) (x y : V) :
    legal (π x) (π y) = legal x y := by
  unfold legal
  rw [hπ]
  by_cases h : x = y
  · subst y
    simp
  · have h' : π x ≠ π y := fun he => h (π.injective he)
    have h₁ : (π x == π y) = false := beq_eq_false_iff_ne.mpr h'
    have h₂ : (x == y) = false := beq_eq_false_iff_ne.mpr h
    change (!(π x == π y) && !adjacent x y) = (!(x == y) && !adjacent x y)
    rw [h₁, h₂]

private def transport (π : V ≃ V) (f : V → V) : V → V :=
  fun x => π (f (π.symm x))

private theorem transport_legal (π : V ≃ V)
    (hπ : ∀ x y, adjacent (π x) (π y) = adjacent x y)
    (f : V → V) (hf : ∀ x, legal x (f x) = true) (x : V) :
    legal x (transport π f x) = true := by
  simpa only [transport, Equiv.apply_symm_apply] using
    (legal_congr π hπ (π.symm x) (f (π.symm x))).trans (hf (π.symm x))

private theorem transport_wins (π : V ≃ V)
    (hπ : ∀ x y, adjacent (π x) (π y) = adjacent x y) (f g : V → V) :
    (winPairs (transport π f) (transport π g)).card = (winPairs f g).card := by
  apply Finset.card_bij' (fun p _ => (π.symm p.1, π.symm p.2)) (fun p _ => (π p.1, π p.2))
  · rintro ⟨x, y⟩ hp
    simp only [winPairs, mem_filter, mem_univ, true_and, transport,
      Equiv.apply_eq_iff_eq] at hp ⊢
    have hxy := hπ (π.symm x) (π.symm y)
    simp only [Equiv.apply_symm_apply] at hxy
    exact ⟨hxy.symm.trans hp.1, hp.2⟩
  · rintro ⟨x, y⟩ hp
    simpa [winPairs, transport, hπ] using hp
  · rintro ⟨x, y⟩ _
    simp
  · rintro ⟨x, y⟩ _
    simp

private def atCenter (f : V → V) (z : V) : Finset V :=
  univ.filter (fun x => f x = z)

private def atMeeting (f g : V → V) (z : V) : Finset (V × V) :=
  (winPairs f g).filter (fun p => f p.1 = z)

private theorem transport_center (π : V ≃ V) (f : V → V) (z : V) :
    (atCenter (transport π f) (π z)).card = (atCenter f z).card := by
  apply Finset.card_bij' (fun x _ => π.symm x) (fun x _ => π x)
  · simp [atCenter, transport]
  · simp [atCenter, transport]
  · simp
  · simp

private theorem transport_meeting (π : V ≃ V)
    (hπ : ∀ x y, adjacent (π x) (π y) = adjacent x y) (f g : V → V) (z : V) :
    (atMeeting (transport π f) (transport π g) (π z)).card = (atMeeting f g z).card := by
  apply Finset.card_bij' (fun p _ => (π.symm p.1, π.symm p.2)) (fun p _ => (π p.1, π p.2))
  · rintro ⟨x, y⟩ hp
    have hxy := hπ (π.symm x) (π.symm y)
    simp only [Equiv.apply_symm_apply] at hxy
    simpa [atMeeting, winPairs, transport, ← hxy] using hp
  · rintro ⟨x, y⟩ hp
    simpa [atMeeting, winPairs, transport, hπ] using hp
  · rintro ⟨x, y⟩ _
    simp
  · rintro ⟨x, y⟩ _
    simp

private theorem dense_aux (n score : V → ℕ) (hn : (∑ z, n z) = 32)
    (hs : 37 ≤ ∑ z, score z) (hz : ∀ z, n z = 0 → score z = 0)
    (w : V) (hw : 0 < n w) : ∃ z, 0 < n z ∧ 37 * n z ≤ 32 * score z := by
  by_contra! h
  have rowLe (z : V) : 32 * score z ≤ 37 * n z := by
    by_cases h0 : n z = 0
    · simp [h0, hz z h0]
    · exact (h z (Nat.pos_of_ne_zero h0)).le
  have strict := Finset.sum_lt_sum (s := (univ : Finset V)) (fun z _ => rowLe z)
    ⟨w, mem_univ _, h w hw⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, hn] at strict
  omega

private theorem fiber_total {X Y : Type} [Fintype Y] [DecidableEq Y]
    (s : Finset X) (q : X → Y) :
    (∑ y : Y, (s.filter (fun x => q x = y)).card) = s.card :=
  (Finset.card_eq_sum_card_fiberwise (f := q) (s := s) (t := univ)
    (fun _ _ => mem_univ _)).symm

private theorem dense_meeting (f g : V → V) (h : 37 ≤ (winPairs f g).card) :
    ∃ z : V, 0 < (atCenter f z).card + (atCenter g z).card ∧
      37 * ((atCenter f z).card + (atCenter g z).card) ≤ 32 * (atMeeting f g z).card := by
  have sums (q : V → V) : (∑ z : V, (atCenter q z).card) = 16 := by
    have hcard : (Finset.univ : Finset V).card = 16 := by simp [V]
    exact (Finset.card_eq_sum_card_fiberwise (f := q) (s := (univ : Finset V))
      (t := (univ : Finset V)) (fun _ _ => mem_univ _)).symm.trans hcard
  have scores : (∑ z : V, (atMeeting f g z).card) = (winPairs f g).card := by
    exact fiber_total (winPairs f g) (fun p : V × V => f p.1)
  refine dense_aux (fun z => (atCenter f z).card + (atCenter g z).card)
    (fun z => (atMeeting f g z).card) ?_ ?_ ?_ (f 0) ?_
  · rw [Finset.sum_add_distrib, sums f, sums g]
  · rw [scores]
    exact h
  · intro z hzero
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hx : p.1 ∈ atCenter f z := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨p.1, hx⟩)) (Nat.add_eq_zero_iff.mp hzero).1
  · have hp : 0 < (atCenter f (f 0)).card := Finset.card_pos.mpr
        ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

/-- Vertices that can choose the empty meeting vertex, in low-bit order. -/
private def eligible (i : Fin 10) : V :=
  (![1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : Fin 10 → V) i

private theorem eligible_inj : Function.Injective eligible := by
  change ∀ i j, eligible i = eligible j → i = j
  decide

private theorem eligible_iff : ∀ x : V, legal x 0 = true ↔ ∃ i, eligible i = x := by
  decide

private abbrev Mask := Fin 1024

private def encode (mark : Fin 10 → Bool) : Mask :=
  ⟨(BitVec.ofBoolListLE (List.ofFn mark)).toNat, by
    have h := (BitVec.ofBoolListLE (List.ofFn mark)).isLt
    simpa using h⟩

private theorem encode_bit (mark : Fin 10 → Bool) (i : Fin 10) :
    (encode mark).val.testBit i.val = mark i := by
  change (BitVec.ofBoolListLE (List.ofFn mark)).toNat.testBit i.val = mark i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  have hi : i.val < (List.ofFn mark).length := by simp
  rw [List.getD_eq_getElem (l := List.ofFn mark) (d := false) hi]
  simp only [List.getElem_ofFn]

private def selected (a : Mask) : List V :=
  ((List.finRange 10).filter fun i => a.val.testBit i.val).map eligible

private theorem selected_nodup (a : Mask) : (selected a).Nodup :=
  ((List.nodup_finRange 10).filter _).map eligible_inj

private theorem mem_selected_encode (f : V → V) (hf : ∀ x, legal x (f x) = true) (x : V) :
    x ∈ selected (encode (fun i => f (eligible i) == 0)) ↔ f x = 0 := by
  constructor
  · simp only [selected, List.mem_map, List.mem_filter, encode_bit, beq_iff_eq]
    rintro ⟨i, ⟨_, h⟩, rfl⟩
    exact h
  · intro h
    have hl := hf x
    rw [h] at hl
    obtain ⟨i, rfl⟩ := (eligible_iff x).mp hl
    exact List.mem_map.mpr ⟨i, by simp [encode_bit, h], rfl⟩

private def remaining (a : Mask) : List V :=
  indices.filter fun x => !(selected a).contains x

private def countBetween (a b : Mask) : Nat :=
  ((selected a).map fun x => (selected b).countP (adjacent x)).sum

private theorem nat_indicator {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ x ∈ s, if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

private theorem list_count_agrees {α : Type} [DecidableEq α] (xs : List α) (h : xs.Nodup)
    (p : α → Bool) : xs.countP p = (xs.toFinset.filter fun x => p x = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _)]
  congr 1
  ext x
  simp [and_comm]

private theorem meeting_eq (a b : Mask) (f g : V → V)
    (ha : ∀ x, x ∈ selected a ↔ f x = 0) (hb : ∀ x, x ∈ selected b ↔ g x = 0) :
    (atMeeting f g 0).card = countBetween a b := by
  have H : (atMeeting f g 0) =
      ((selected a).toFinset ×ˢ (selected b).toFinset).filter (fun p => adjacent p.1 p.2 = true) := by
    ext p
    simp only [atMeeting, winPairs, mem_filter, mem_univ, true_and, mem_product,
      List.mem_toFinset, ha, hb]
    constructor
    · exact fun h => ⟨⟨h.2, h.1.2.symm.trans h.2⟩, h.1.1⟩
    · exact fun h => ⟨⟨h.2, h.1.1.trans h.1.2.symm⟩, h.1.1⟩
  rw [H]
  unfold countBetween
  rw [← nat_indicator, Finset.sum_product, ← List.sum_toFinset _ (selected_nodup a)]
  apply Finset.sum_congr rfl
  intro x _
  rw [list_count_agrees _ (selected_nodup b), nat_indicator]

private def neighborhoods (x : V) : List V :=
  indices.filter (adjacent x)

private def rows (a b : Mask) : Rows V :=
  (remaining a).map fun x =>
    ((indices.filter fun z => z != 0 && legal x z) : List V).map fun z =>
      ((neighborhoods x).filter fun y => !(selected b).contains y && legal y z).map
        (fun y => (y, z))

private def remainderWins (f g : V → V) : Finset (V × V) :=
  (winPairs f g).filter fun p => f p.1 ≠ 0

private theorem remainder_le (a b : Mask) (f g : V → V)
    (hf : ∀ x, legal x (f x) = true) (hg : ∀ x, legal x (g x) = true)
    (ha : ∀ x, x ∈ selected a ↔ f x = 0) (hb : ∀ x, x ∈ selected b ↔ g x = 0) :
    (remainderWins f g).card ≤ bestResponse (rows a b) g := by
  have remA (x : V) : x ∈ remaining a ↔ f x ≠ 0 := by simp [remaining, indices, ha]
  have remB (x : V) : x ∈ remaining b ↔ g x ≠ 0 := by simp [remaining, indices, hb]
  have H : (remainderWins f g) =
      ((remaining a).toFinset ×ˢ (remaining b).toFinset).filter
        (fun p => adjacent p.1 p.2 = true ∧ f p.1 = g p.2) := by
    ext p
    simp only [remainderWins, winPairs, mem_filter, mem_univ, true_and, mem_product,
      List.mem_toFinset, remA, remB]
    constructor
    · exact fun h => ⟨⟨h.2, fun hz => h.2 (h.1.2.trans hz)⟩, h.1⟩
    · exact fun h => ⟨h.2, h.1.1⟩
  rw [H, ← nat_indicator, Finset.sum_product]
  have hn : (remaining a).Nodup := (List.nodup_finRange 16).filter _
  let fsum (x : V) := ∑ y ∈ (remaining b).toFinset,
    if adjacent x y = true ∧ f x = g y then 1 else 0
  change (∑ x ∈ (remaining a).toFinset, fsum x) ≤ _
  rw [List.sum_toFinset fsum hn]
  unfold bestResponse rows
  rw [List.map_map]
  apply sum_le_of_mem
  intro x hx
  dsimp only [Function.comp_apply]
  let hits := ((neighborhoods x).filter fun y =>
    !(selected b).contains y && legal y (f x)).map (fun y => (y, f x))
  have hh : hits ∈ (indices.filter fun z => z != 0 && legal x z).map (fun z =>
      ((neighborhoods x).filter fun y => !(selected b).contains y && legal y z).map
        (fun y => (y, z))) := by
    apply List.mem_map.mpr
    exact ⟨f x, by simp [indices, (remA x).mp hx, hf x], rfl⟩
  refine le_trans ?_ (le_rowMax (fun hits => hits.countP (fun h => g h.1 == h.2)) hh)
  simp only [hits, List.countP_map]
  let ys := (neighborhoods x).filter fun y => !(selected b).contains y && legal y (f x)
  change _ ≤ ys.countP (fun y => g y == f x)
  have hy : ys.Nodup := ((List.nodup_finRange 16).filter _).filter _
  unfold fsum
  rw [list_count_agrees ys hy, nat_indicator]
  apply Finset.card_le_card
  intro y h
  simp only [mem_filter, List.mem_toFinset, remB] at h ⊢
  rcases h with ⟨hy, hadj, heq⟩
  have hy' : y ∉ selected b := fun hm => hy ((hb y).mp hm)
  simp [ys, neighborhoods, indices, hadj, heq, hy', hg y]

private theorem remainder_swap (f g : V → V) :
    (remainderWins f g).card = (remainderWins g f).card := by
  have sy : ∀ x y : V, adjacent x y = adjacent y x := by decide
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [remainderWins, winPairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨⟨(sy _ _).trans hp.1.1, hp.1.2.symm⟩, hp.1.2 ▸ hp.2⟩
  · rintro ⟨x, y⟩ hp
    simp only [remainderWins, winPairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨⟨(sy _ _).trans hp.1.1, hp.1.2.symm⟩, hp.1.2 ▸ hp.2⟩
  · intro p _
    exact Prod.eta p
  · intro p _
    exact Prod.eta p

private def dense (a b : Mask) : Bool :=
  let n := (selected a).length + (selected b).length
  decide (0 < n ∧ 37 * n ≤ 32 * countBetween a b)

private theorem selected_card (a : Mask) (f : V → V)
    (h : ∀ x, x ∈ selected a ↔ f x = 0) : (selected a).length = (atCenter f 0).card := by
  rw [← List.toFinset_card_of_nodup (selected_nodup a)]
  congr 1
  ext x
  simp [atCenter, h]



/-- Coordinate transpositions on the low-bit model, taking the reconstructed fifth bit
into account. Each row is checked to be an adjacency-preserving involution fixing zero. -/
private def swap (k : Fin 10) (x : V) : V :=
  (![![0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15],
     ![0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
     ![0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
     ![0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 15, 14],
     ![0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15],
     ![0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
     ![0, 3, 2, 1, 6, 5, 4, 7, 10, 9, 8, 11, 12, 15, 14, 13],
     ![0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15],
     ![0, 5, 6, 3, 4, 1, 2, 7, 12, 9, 10, 15, 8, 13, 14, 11],
     ![0, 9, 10, 3, 12, 5, 6, 15, 8, 1, 2, 11, 4, 13, 14, 7]] : Fin 10 → V → V) k x

private theorem swap_inv : ∀ k x, swap k (swap k x) = x := by decide
private theorem swap_zero : ∀ k, swap k 0 = 0 := by decide
private theorem swap_adj : ∀ k x y, adjacent (swap k x) (swap k y) = adjacent x y := by
  decide

private def swapEquiv (k : Fin 10) : V ≃ V where
  toFun := swap k
  invFun := swap k
  left_inv := swap_inv k
  right_inv := swap_inv k

private theorem swap_center_at (k : Fin 10) (f : V → V) (x : V) :
    transport (swapEquiv k) f x = 0 ↔ f (swap k x) = 0 := by
  change swap k (f (swap k x)) = 0 ↔ _
  constructor
  · intro h
    exact (swapEquiv k).injective (h.trans (swap_zero k).symm)
  · intro h
    rw [h, swap_zero k]

private def swapIndex (k : Fin 10) (i : Fin 10) : Fin 10 :=
  (![![1, 0, 2, 3, 5, 4, 6, 8, 7, 9],
     ![3, 1, 5, 0, 4, 2, 6, 9, 8, 7],
     ![6, 1, 8, 3, 9, 5, 0, 7, 2, 4],
     ![0, 2, 1, 4, 3, 5, 7, 6, 8, 9],
     ![0, 3, 4, 1, 2, 5, 6, 7, 9, 8],
     ![0, 6, 7, 3, 4, 9, 1, 2, 8, 5],
     ![2, 1, 0, 5, 4, 3, 8, 7, 6, 9],
     ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9],
     ![4, 5, 2, 3, 0, 1, 9, 7, 8, 6],
     ![7, 8, 2, 9, 4, 5, 6, 0, 1, 3]] : Fin 10 → Fin 10 → Fin 10) k i

private theorem swapIndex_correct : ∀ k i, eligible (swapIndex k i) = swap k (eligible i) := by
  decide

private def swapMask (k : Fin 10) (a : Mask) : Mask :=
  encode fun i => a.val.testBit (swapIndex k i).val

private theorem mem_selected_bit (a : Mask) (i : Fin 10) :
    eligible i ∈ selected a ↔ a.val.testBit i.val = true := by
  simp only [selected, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [eligible_inj h] at hj
  · exact fun h => ⟨i,h,rfl⟩

private theorem selected_swap (k : Fin 10) (a : Mask) (x : V) :
    x ∈ selected (swapMask k a) ↔ swap k x ∈ selected a := by
  have help (y : V) (hy : y ∈ selected a) : legal y 0 = true := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact (eligible_iff _).mpr ⟨i, rfl⟩
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have ht := (List.mem_filter.mp hi).2
    change (swapMask k a).val.testBit i.val = true at ht
    rw [swapMask, encode_bit] at ht
    rw [← swapIndex_correct]
    exact (mem_selected_bit _ _).mpr ht
  · intro h
    have hl := legal_congr (swapEquiv k) (swap_adj k) x 0
    change legal (swap k x) (swap k 0) = legal x 0 at hl
    rw [swap_zero k, help _ h] at hl
    obtain ⟨i, rfl⟩ := (eligible_iff x).mp hl.symm
    apply (mem_selected_bit _ _).mpr
    rw [swapMask, encode_bit, ← mem_selected_bit, swapIndex_correct]
    exact h

private def representatives : List Mask := [0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63, 75, 76, 77, 79, 84, 85, 86, 87, 94, 95, 116, 117, 119, 127, 222, 223, 225, 227, 230, 231, 235, 236, 237, 238, 239, 254, 255, 504, 505, 507, 511, 1023]

private abbrev OrbitCover : Prop :=
  ∀ a : Mask, a ∈ representatives ∨ ∃ k : Fin 10, (swapMask k a).val < a.val

private def key (a b : Mask) : Nat := 1024 * a.val + b.val

private def normal (a b : Mask) : Prop :=
  key a b ≤ key b a ∧
  ∀ k : Fin 10,
    key a b ≤ key (swapMask k a) (swapMask k b) ∧
    key a b ≤ key (swapMask k b) (swapMask k a)

private instance (a b : Mask) : Decidable (normal a b) := by
  unfold normal
  infer_instance

private theorem dense_iff (a b : Mask) (f g : V → V)
    (ha : ∀ x, x ∈ selected a ↔ f x = 0) (hb : ∀ x, x ∈ selected b ↔ g x = 0) :
    dense a b = true ↔
      0 < (atCenter f 0).card + (atCenter g 0).card ∧
      37 * ((atCenter f 0).card + (atCenter g 0).card) ≤ 32 * (atMeeting f g 0).card := by
  simp only [dense, decide_eq_true_eq, selected_card a f ha, selected_card b g hb,
    meeting_eq a b f g ha hb]

private theorem countBetween_swap (a b : Mask) : countBetween a b = countBetween b a := by
  have expr (a b : Mask) : countBetween a b =
      ∑ x ∈ (selected a).toFinset, ∑ y ∈ (selected b).toFinset,
        if adjacent x y then 1 else 0 := by
    unfold countBetween
    rw [← List.sum_toFinset _ (selected_nodup a)]
    apply Finset.sum_congr rfl
    intro x _
    rw [list_count_agrees _ (selected_nodup b), nat_indicator]
  have sym : ∀ x y : V, adjacent x y = adjacent y x := by decide
  rw [expr, expr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [sym x y]

private theorem dense_swap (a b : Mask) : dense a b = dense b a := by
  unfold dense
  rw [Nat.add_comm, countBetween_swap]

private theorem winPairs_swap (f g : V → V) :
    (winPairs f g).card = (winPairs g f).card := by
  have sy : ∀ x y : V, adjacent x y = adjacent y x := by decide
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [winPairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(sy _ _).trans hp.1, hp.2.symm⟩
  · intro p hp
    simp only [winPairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(sy _ _).trans hp.1, hp.2.symm⟩
  · intro p _
    exact Prod.eta p
  · intro p _
    exact Prod.eta p

/-- The finite work remaining after centering and coordinate and party symmetry. -/
private abbrev Certificate : Prop :=
  ∀ a ∈ representatives, ∀ b, dense a b = true → normal a b →
    ∀ f g : V → V, (∀ x, legal x (f x) = true) → (∀ x, legal x (g x) = true) →
      (∀ x, x ∈ selected a ↔ f x = 0) → (∀ x, x ∈ selected b ↔ g x = 0) →
      (winPairs f g).card ≤ 36

private theorem all_centred (cover : OrbitCover) (certificate : Certificate)
    (a b : Mask) (f g : V → V)
    (hf : ∀ x, legal x (f x) = true) (hg : ∀ x, legal x (g x) = true)
    (ha : ∀ x, x ∈ selected a ↔ f x = 0) (hb : ∀ x, x ∈ selected b ↔ g x = 0)
    (hd : dense a b = true) :
    (winPairs f g).card ≤ 36 := by
  generalize hN : key a b = N
  induction N using Nat.strong_induction_on generalizing a b f g with
  | h N ih =>
    have smaller (a' b' : Mask) (hk : key a' b' < key a b) :=
      ih (key a' b') (hN ▸ hk) a' b'
    have permute (k : Fin 10) :
        let π := swapEquiv k
        let f' := transport π f
        let g' := transport π g
        (∀ x, legal x (f' x) = true) ∧ (∀ x, legal x (g' x) = true) ∧
        (∀ x, x ∈ selected (swapMask k a) ↔ f' x = 0) ∧
        (∀ x, x ∈ selected (swapMask k b) ↔ g' x = 0) ∧
        dense (swapMask k a) (swapMask k b) = true := by
      let π := swapEquiv k
      let f' := transport π f
      let g' := transport π g
      have ha' (x : V) : x ∈ selected (swapMask k a) ↔ f' x = 0 :=
        (selected_swap k a x).trans ((ha _).trans (swap_center_at k f x).symm)
      have hb' (x : V) : x ∈ selected (swapMask k b) ↔ g' x = 0 :=
        (selected_swap k b x).trans ((hb _).trans (swap_center_at k g x).symm)
      refine ⟨transport_legal π (swap_adj k) f hf, transport_legal π (swap_adj k) g hg,
        ha', hb', (dense_iff _ _ f' g' ha' hb').mpr ?_⟩
      have hcA := transport_center π f 0
      have hcB := transport_center π g 0
      have hcW := transport_meeting π (swap_adj k) f g 0
      have hπ0 : π 0 = 0 := swap_zero k
      rw [hπ0] at hcA hcB hcW
      rw [hcA, hcB, hcW]
      exact (dense_iff a b f g ha hb).mp hd
    by_cases hn : normal a b
    · obtain hh | ⟨k, hk⟩ := cover a
      · exact certificate a hh b hd hn f g hf hg ha hb
      · have h := (hn.2 k).1
        have h₁ := b.isLt
        have h₂ := (swapMask k b).isLt
        unfold key at h
        omega
    · have hdesc : key b a < key a b ∨ ∃ k : Fin 10,
          key (swapMask k a) (swapMask k b) < key a b ∨
          key (swapMask k b) (swapMask k a) < key a b := by
        by_contra! bad
        apply hn
        exact ⟨bad.1, bad.2⟩
      rcases hdesc with hk | ⟨k, hk | hk⟩
      · rw [winPairs_swap f g]
        exact smaller b a hk g f hg hf hb ha ((dense_swap a b) ▸ hd) rfl
      · obtain ⟨hf', hg', ha', hb', hd'⟩ := permute k
        rw [← transport_wins (swapEquiv k) (swap_adj k) f g]
        exact smaller (swapMask k a) (swapMask k b) hk _ _ hf' hg' ha' hb' hd' rfl
      · obtain ⟨hf', hg', ha', hb', hd'⟩ := permute k
        rw [← transport_wins (swapEquiv k) (swap_adj k) f g, winPairs_swap]
        exact smaller (swapMask k b) (swapMask k a) hk _ _ hg' hf' hb' ha'
          ((dense_swap (swapMask k a) (swapMask k b)) ▸ hd') rfl

theorem fiberBound_of_certificate
    (cover : OrbitCover) (certificate : Certificate)
    (f g : V → V) (hf : ∀ x, legal x (f x) = true) (hg : ∀ x, legal x (g x) = true) :
    (winPairs f g).card ≤ 36 := by
  by_contra! h
  obtain ⟨z, hn, hd⟩ := dense_meeting f g (by omega)
  let π := translate z
  let f' := transport π f
  let g' := transport π g
  have hf' := transport_legal π (xor_adj z) f hf
  have hg' := transport_legal π (xor_adj z) g hg
  let a := encode (fun i => f' (eligible i) == 0)
  let b := encode (fun i => g' (eligible i) == 0)
  have ha := mem_selected_encode f' hf'
  have hb := mem_selected_encode g' hg'
  have hz : π z = 0 := xor_center z
  have hfa := transport_center π f z
  have hgb := transport_center π g z
  have he := transport_meeting π (xor_adj z) f g z
  rw [hz] at hfa hgb he
  have hDense : dense a b = true := by
    apply decide_eq_true
    rw [selected_card _ _ ha, selected_card _ _ hb, ← meeting_eq _ _ _ _ ha hb, hfa, hgb, he]
    exact ⟨hn, hd⟩
  have upper := all_centred cover certificate a b f' g' hf' hg' ha hb hDense
  rw [transport_wins π (xor_adj z)] at upper
  omega


end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
