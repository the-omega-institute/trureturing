/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MonochromaticStarRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full-star parity corrections rule out the last mixed incidence shape. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeComponentBoundary
import Mathlib.Data.Finset.SymmDiff

/-! Odd-neighbour completion of coordinate stars. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity

open Finset
open scoped symmDiff
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (flip_comm)
open BalancedCubeComponentBoundary (directions flip_injective mem_directions)

open Classical in
private def oddBank {n : ℕ} (T : Finset (Q n)) : Finset (Q n) :=
  univ.filter (fun x => Odd (directions T x).card)

private theorem flip_flip_flip_image_iff {n : ℕ} (c : Q n) (I : Finset (Fin n))
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ I) (k : Fin n) :
    flip (flip (flip c i) j) k ∈ I.image (flip c) ↔
      k = j ∨ k = i ∧ j ∈ I := by
  classical
  by_cases hkj : k = j
  · subst k
    simp only [BalancedCriticalSpectrum.flip_flip, true_or, iff_true]
    exact mem_image_of_mem _ hi
  by_cases hki : k = i
  · subst k
    rw [flip_comm c i j, BalancedCriticalSpectrum.flip_flip]
    constructor
    · intro h
      obtain ⟨l, hl, he⟩ := mem_image.mp h
      exact Or.inr ⟨rfl, flip_injective c he ▸ hl⟩
    · rintro (h | ⟨_, h⟩)
      · exact (hij h).elim
      · exact mem_image_of_mem _ h
  · constructor
    · intro h
      obtain ⟨l, _, he⟩ := mem_image.mp h
      have hli : l = i := by
        by_contra hli
        have hv := congrFun he i
        simp only [BalancedCriticalSpectrum.flip, Function.update_of_ne (Ne.symm hli), Function.update_of_ne (Ne.symm hki),
          Function.update_of_ne hij, Function.update_self] at hv
        cases hc : c i <;> simp [hc] at hv
      subst l
      have hv := congrFun he j
      simp only [BalancedCriticalSpectrum.flip, Function.update_of_ne hij.symm, Function.update_of_ne (Ne.symm hkj),
        Function.update_self] at hv
      cases hc : c j <;> simp [hc] at hv
    · rintro (h | ⟨h, _⟩)
      · exact (hkj h).elim
      · exact (hki h).elim

open Classical in
private theorem double_flip_in_oddBank_iff {n : ℕ} (c : Q n) (I : Finset (Fin n))
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ I) :
    flip (flip c i) j ∈ oddBank (I.image (flip c)) ↔ j ∉ I := by
  have he :
      directions (I.image (flip c)) (flip (flip c i) j) =
        if j ∈ I then {i, j} else {j} := by
    ext k
    rw [mem_directions, flip_flip_flip_image_iff c I hij hi k]
    by_cases hj : j ∈ I
    · simp [hj, or_comm]
    · simp [hj]
  simp [oddBank, he]
  split
  · simp_all
  · simp_all

open Classical in
private theorem centre_in_oddBank_iff {n : ℕ} (c : Q n) (I : Finset (Fin n)) :
    c ∈ oddBank (I.image (flip c)) ↔ Odd I.card := by
  have he : directions (I.image (flip c)) c = I := by
    ext k
    rw [mem_directions]
    exact ⟨fun h => by
      obtain ⟨l, hl, he⟩ := mem_image.mp h
      exact flip_injective c he ▸ hl, mem_image_of_mem _⟩
  simp [oddBank, he]

open Classical in
private theorem directions_between_distinct_star_leaves {n : ℕ}
    (c : Q n) {i j : Fin n} (hij : i ≠ j) :
    directions (univ.image (flip (flip c j))) (flip c i) = {i, j} := by
  ext k
  rw [mem_directions]
  have htransport :
      flip (flip c i) k ∈ univ.image (flip (flip c j)) ↔
        flip (flip (flip c i) j) k ∈ univ.image (flip c) := by
    constructor
    · intro h
      obtain ⟨l, _, hl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨l, mem_univ _, ?_⟩
      have he := congrArg (fun x => flip x j) hl
      rw [flip_comm (flip c j) l j, BalancedCriticalSpectrum.flip_flip,
        flip_comm (flip c i) k j] at he
      exact he
    · intro h
      obtain ⟨l, _, hl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨l, mem_univ _, ?_⟩
      have he := congrArg (fun x => flip x j) hl
      rw [flip_comm (flip (flip c i) j) k j, BalancedCriticalSpectrum.flip_flip,
        flip_comm c l j] at he
      exact he
  rw [htransport, flip_flip_flip_image_iff c univ hij (mem_univ _) k]
  simp [or_comm]

open Classical in
private theorem oddBank_full_star {n : ℕ} (c : Q n) (hn : Odd n) :
    oddBank (univ.image (flip c)) = {c} := by
  ext x
  constructor
  · intro hx
    by_contra hxneq
    have hodd : Odd (directions (univ.image (flip c)) x).card := by
      simpa [oddBank] using hx
    have hpos : 0 < (directions (univ.image (flip c)) x).card := by
      obtain ⟨l, hl⟩ := hodd
      omega
    obtain ⟨k, hk⟩ := card_pos.mp hpos
    obtain ⟨j, _, hj⟩ := mem_image.mp ((mem_directions _ _ _).mp hk)
    have hr : x = flip (flip c j) k := by
      simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun y => flip y k) hj.symm
    have hjk : j ≠ k := by
      intro he
      subst k
      exact hxneq (mem_singleton.mpr (by simpa only [BalancedCriticalSpectrum.flip_flip] using hr))
    rw [hr, double_flip_in_oddBank_iff c univ hjk (mem_univ _)] at hx
    exact hx (mem_univ _)
  · intro hx
    obtain rfl := mem_singleton.mp hx
    simpa [centre_in_oddBank_iff] using hn

open Classical in
/-- A full five-leaf star can absorb a transverse parity correction from a
second star only if its centre is removed. At any other corrected leaf,
two free neighbours and one transverse neighbour use the cubic budget. -/
private theorem full_star_correction_capacity
    (c r : Q 5) (K B : Finset (Q 5))
    (hK : K ⊆ univ.image (flip c))
    (hdeg : ∀ x ∈ oddBank (univ.image (flip r)) ∆ K,
      (directions (univ.image (flip r)) x).card +
        (if x ∈ K then 1 else 0) + (if x ∈ B then 2 else 0) ≤ 3) :
    r ∈ K ∧ K ∩ B ⊆ {r} := by
  simp only [oddBank_full_star r (by decide : Odd 5)] at hdeg
  have hr : r ∈ K := by
    by_contra hn
    have hmem : r ∈ ({r} : Finset (Q 5)) ∆ K :=
      mem_symmDiff.mpr (Or.inl ⟨mem_singleton_self _, hn⟩)
    have h := hdeg r hmem
    have hfull : directions (univ.image (flip r)) r = univ := by
      ext j
      simp only [mem_directions, mem_univ, iff_true]
      exact mem_image_of_mem _ (mem_univ _)
    rw [hfull, card_univ, Fintype.card_fin] at h
    omega
  refine ⟨hr, ?_⟩
  intro x hx
  obtain ⟨hxK, hxB⟩ := mem_inter.mp hx
  apply mem_singleton.mpr
  by_contra hxr
  have hmem : x ∈ ({r} : Finset (Q 5)) ∆ K :=
    mem_symmDiff.mpr (Or.inr ⟨hxK, by simpa using hxr⟩)
  have h := hdeg x hmem
  obtain ⟨i, _, hi⟩ := mem_image.mp (hK hxK)
  obtain ⟨j, _, hj⟩ := mem_image.mp (hK hr)
  have hij : i ≠ j := fun h => hxr (hi.symm.trans ((congrArg (flip c) h).trans hj))
  rw [← hi, ← hj, directions_between_distinct_star_leaves c hij, card_pair hij] at h
  have hxK' : flip c i ∈ K := hi.symm ▸ hxK
  have hxB' : flip c i ∈ B := hi.symm ▸ hxB
  simp [hxK', hxB'] at h

section

variable {α : Type*} [DecidableEq α]

/-- The row has no unique neighbour, so the symmetric difference of its three
banks consists exactly of their triple intersection. With two repeated
neighbours at the next row, this forces the two capacity obstructions. -/
private theorem no_singleton_bank_intersections {A B E Z : Finset α}
    (hA : A.card = 3) (hB : B.card = 3) (hE : E.card ≤ 3)
    (hrow : A ∆ B ∆ E = A ∩ B ∩ E)
    (hK : E ∆ Z ⊆ A) :
    Z.card ≤ 4 ∧
      (Z.card = 4 → 2 ≤ ((A ∆ B ∆ Z) ∩ B).card) ∧
      (E.card = 3 → Z.card = 3 → (E ∆ Z).Nonempty →
        3 ≤ ((E ∆ Z) ∩ B).card + ((A ∆ B ∆ Z) ∩ B).card) := by
  let L := A ∩ B ∩ E
  let K := E ∆ Z
  let T := A ∆ B ∆ Z
  have hL : A ∆ B ∆ E = L := hrow
  have hT : T = L ∆ K := by
    dsimp [T, K]
    rw [← hL, symmDiff_assoc (A ∆ B), symmDiff_symmDiff_cancel_left]
  have hEsplit : E = (A ∆ B) ∪ L := by
    ext x
    have hx := Finset.ext_iff.mp hL x
    simp only [L, mem_symmDiff, mem_inter, mem_union] at hx ⊢
    tauto
  have hEdis : Disjoint (A ∆ B) L := by
    apply disjoint_left.mpr
    intro x
    simp only [L, mem_symmDiff, mem_inter]
    tauto
  have hLsubB : L ⊆ B := fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).2
  have hsumE : E.card = (A ∆ B).card + L.card := by
    conv_lhs => rw [hEsplit, card_union_of_disjoint hEdis]
  have hEsup : E ⊆ A ∪ B := by
    rw [hEsplit]
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact symmDiff_subset_union hx
    · exact mem_union_right _ (hLsubB hx)
  have hZsup : Z ⊆ A ∪ B := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact hEsup hxE
    · exact mem_union_left _ (hK (mem_symmDiff.mpr (Or.inr ⟨hx, hxE⟩)))
  have hsplit : (A ∆ B) ∪ (A ∩ B) = A ∪ B := by
    ext x
    simp only [mem_symmDiff, mem_union, mem_inter]
    tauto
  have hdis : Disjoint (A ∆ B) (A ∩ B) := by
    apply disjoint_left.mpr
    intro x
    simp only [mem_symmDiff, mem_inter]
    tauto
  have hsum := card_union_add_card_inter A B
  have hsum' : (A ∆ B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← card_union_of_disjoint hdis, hsplit]
  have hbound : (A ∪ B).card ≤ 4 := by omega
  have hZbound := card_le_card hZsup
  refine ⟨hZbound.trans hbound, ?_, ?_⟩
  · intro hZ
    have hEq : Z = A ∪ B := eq_of_subset_of_card_le hZsup (by omega)
    have hEqT : T = A ∩ B := by
      ext x
      simp only [T, hEq, mem_symmDiff, mem_union, mem_inter]
      tauto
    change 2 ≤ (T ∩ B).card
    rw [hEqT, inter_assoc, inter_self]
    omega
  · intro hE3 hZ3 hKnonempty
    have hZE : ¬ Z ⊆ E := by
      intro hSub
      have hEq : Z = E := eq_of_subset_of_card_le hSub (hE3.trans hZ3.symm).le
      simpa [hEq] using hKnonempty
    obtain ⟨x, hxZ, hxE⟩ := not_subset.mp hZE
    have hxK : x ∈ K := mem_symmDiff.mpr (Or.inr ⟨hxZ, hxE⟩)
    have hxA : x ∈ A := hK hxK
    have hxB : x ∈ B := by
      by_contra hnotB
      exact hxE (hEsplit ▸ mem_union_left _ (mem_symmDiff.mpr (Or.inl ⟨hxA, hnotB⟩)))
    have hxL : x ∉ L := fun hx => hxE (mem_inter.mp hx).2
    have hxT : x ∈ T := hT.symm ▸ mem_symmDiff.mpr (Or.inr ⟨hxK, hxL⟩)
    have hLpos : 0 < L.card := by omega
    obtain ⟨y, hyL⟩ := card_pos.mp hLpos
    have hyB := hLsubB hyL
    have hxy : x ≠ y := fun h => hxL (h.symm ▸ hyL)
    have hxKB : x ∈ K ∩ B := mem_inter.mpr ⟨hxK, hxB⟩
    have hxTB : x ∈ T ∩ B := mem_inter.mpr ⟨hxT, hxB⟩
    have hKpos := card_pos.mpr ⟨x, hxKB⟩
    have hTpos := card_pos.mpr ⟨x, hxTB⟩
    change 3 ≤ (K ∩ B).card + (T ∩ B).card
    by_cases hyK : y ∈ K
    · have htwo := card_le_card
        (insert_subset hxKB (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyK, hyB⟩)))
      rw [card_pair hxy] at htwo
      omega
    · have hyT : y ∈ T := hT.symm ▸ mem_symmDiff.mpr (Or.inl ⟨hyL, hyK⟩)
      have htwo := card_le_card
        (insert_subset hxTB (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyT, hyB⟩)))
      rw [card_pair hxy] at htwo
      omega


end

open Classical in
/-- In the transverse shape with extra pure patterns 12 and 134, the
no-singleton row and the two repeated-neighbour rows already contradict
subcubicity for each allowed count. -/
private theorem no_final_shape
    (c : Q 5) (A B E Z : Finset (Q 5))
    (hAstar : A ⊆ univ.image (flip c))
    (hA : A.card = 3) (hB : B.card = 3) (hE : E.card ≤ 3)
    (hrow : A ∆ B ∆ E = A ∩ B ∩ E)
    (hK : E ∆ Z ⊆ A)
    (hProfiles : Z.card = 5 ∨ Z.card = 4 ∨ (Z.card = 3 ∧ E.card = 3))
    (hG : Z.card ≤ 4 → ∃ r : Q 5,
      ∀ x ∈ oddBank (univ.image (flip r)) ∆ (A ∆ B ∆ Z),
        (directions (univ.image (flip r)) x).card +
          (if x ∈ A ∆ B ∆ Z then 1 else 0) + (if x ∈ B then 2 else 0) ≤ 3)
    (hF : Z.card = 3 → ∃ r : Q 5,
      ∀ x ∈ oddBank (univ.image (flip r)) ∆ (E ∆ Z),
        (directions (univ.image (flip r)) x).card +
          (if x ∈ E ∆ Z then 1 else 0) + (if x ∈ B then 2 else 0) ≤ 3) :
    False := by
  have hident : A ∆ B ∆ Z = (A ∩ B ∩ E) ∆ (E ∆ Z) := by
    rw [← hrow, symmDiff_assoc (A ∆ B), symmDiff_symmDiff_cancel_left]
  have hT : A ∆ B ∆ Z ⊆ A := by
    rw [hident]
    exact (symmDiff_subset_union.trans
      (union_subset (inter_subset_left.trans inter_subset_left) hK))
  obtain ⟨hZ, hZ4, hZ3⟩ := no_singleton_bank_intersections hA hB hE hrow hK
  obtain ⟨g, hg⟩ := hG hZ
  have hgB : ((A ∆ B ∆ Z) ∩ B).card ≤ 1 := by
    have h := (full_star_correction_capacity c g _ _ (hT.trans hAstar) hg).2
    simpa using card_le_card h
  rcases hProfiles with h5 | h4 | ⟨h3, he3⟩
  · omega
  · have := hZ4 h4
    omega
  · obtain ⟨f, hf⟩ := hF h3
    obtain ⟨hfK, hfB⟩ := full_star_correction_capacity c f _ _ (hK.trans hAstar) hf
    have hfCard : ((E ∆ Z) ∩ B).card ≤ 1 := by simpa using card_le_card hfB
    have := hZ3 he3 h3 ⟨f, hfK⟩
    omega

private abbrev Mask := Fin 16

private def next (p : Mask) (i : Fin 4) : Mask :=
  Fin.ofNat 16 (p.val ^^^ (2 ^ i.val))

open Classical in
private def rowDegree (B : Mask → Finset (Q 5)) (p : Mask) (u : Q 5) : ℕ :=
  (directions (B p) u).card + (univ.filter (fun i => u ∈ B (next p i))).card

open Classical in
private theorem rowDegree_eq (B : Mask → Finset (Q 5)) (p : Mask) (u : Q 5) :
    rowDegree B p u = (directions (B p) u).card +
      ((if u ∈ B (next p 0) then 1 else 0) + (if u ∈ B (next p 1) then 1 else 0) +
       (if u ∈ B (next p 2) then 1 else 0) + (if u ∈ B (next p 3) then 1 else 0)) := by
  have hUniv : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [rowDegree, card_filter, hUniv]
  rw [sum_insert (by decide : (0 : Fin 4) ∉ ({1,2,3} : Finset (Fin 4))),
    sum_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  ac_rfl

open Classical in
private theorem row_odd_excludes_singleton (B R : Mask → Finset (Q 5))
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u))
    (hRegular : ∀ p u, u ∈ R p → rowDegree B p u = 3)
    (p : Mask) (u : Q 5) :
    rowDegree B p u ≠ 1 := by
  intro h
  have hu := (hParity p u).mpr (h.symm ▸ (by decide : Odd (1 : ℕ)))
  have := hRegular p u hu
  omega

open Classical in
private theorem row_opposite_xor (B R : Mask → Finset (Q 5))
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u)) (p : Mask) :
    R p = oddBank (B p) ∆
      (B (next p 0) ∆ B (next p 1) ∆ B (next p 2) ∆ B (next p 3)) := by
  ext u
  rw [hParity, rowDegree_eq]
  by_cases hO : Odd (directions (B p) u).card <;>
    by_cases h0 : u ∈ B (next p 0) <;> by_cases h1 : u ∈ B (next p 1) <;>
    by_cases h2 : u ∈ B (next p 2) <;> by_cases h3 : u ∈ B (next p 3) <;>
    simp [oddBank, mem_symmDiff, hO, h0, h1, h2, h3, Nat.odd_add,
      ← Nat.not_odd_iff_even] <;> decide

set_option maxHeartbeats 1000000 in
open Classical in
/-- The four count profiles of the extra-pure pair 12 and 134 cannot be
realized by balanced cubic parity sections of the two coordinate cubes. -/
theorem no_twelve_thirteen_four
    (B R : Mask → Finset (Q 5))
    (hZero0 : B 0 = ∅) (hZero1 : B 1 = ∅) (hZero2 : B 2 = ∅)
    (hZero3 : B 3 = ∅) (hZero4 : B 4 = ∅) (hZero8 : B 8 = ∅)
    (hZero13 : B 13 = ∅)
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u))
    (hRegular : ∀ p u, u ∈ R p → rowDegree B p u = 3)
    (c : Q 5) (hAstar : B 5 ⊆ univ.image (flip c))
    (hA : (B 5).card = 3) (hB : (B 6).card = 3) (hE : (B 12).card ≤ 3)
    (hProfile : (B 15).card = 5 ∨ (B 15).card = 4 ∨
      ((B 15).card = 3 ∧ (B 12).card = 3))
    (hGstar : (B 15).card ≤ 4 → ∃ r : Q 5, B 7 = univ.image (flip r))
    (hFstar : (B 15).card = 3 → ∃ r : Q 5, B 14 = univ.image (flip r)) :
    False := by
  have hNo := row_odd_excludes_singleton B R hParity hRegular
  have hAeq : B 9 = B 5 := by
    ext u
    have h := hNo 1 u
    rw [rowDegree_eq] at h
    change (directions (B 1) u).card +
      ((if u ∈ B 0 then 1 else 0) + (if u ∈ B 3 then 1 else 0) +
       (if u ∈ B 5 then 1 else 0) + (if u ∈ B 9 then 1 else 0)) ≠ 1 at h
    rw [hZero1, hZero0, hZero3] at h
    by_cases hi : u ∈ B 5 <;> by_cases hj : u ∈ B 9 <;>
      simp [directions, hi, hj] at h ⊢
  have hBeq : B 10 = B 6 := by
    ext u
    have h := hNo 2 u
    rw [rowDegree_eq] at h
    change (directions (B 2) u).card +
      ((if u ∈ B 3 then 1 else 0) + (if u ∈ B 0 then 1 else 0) +
       (if u ∈ B 6 then 1 else 0) + (if u ∈ B 10 then 1 else 0)) ≠ 1 at h
    rw [hZero2, hZero3, hZero0] at h
    by_cases hi : u ∈ B 6 <;> by_cases hj : u ∈ B 10 <;>
      simp [directions, hi, hj] at h ⊢
  have hrow : B 5 ∆ B 6 ∆ B 12 = B 5 ∩ B 6 ∩ B 12 := by
    ext u
    have h := hNo 4 u
    rw [rowDegree_eq] at h
    change (directions (B 4) u).card +
      ((if u ∈ B 5 then 1 else 0) + (if u ∈ B 6 then 1 else 0) +
       (if u ∈ B 0 then 1 else 0) + (if u ∈ B 12 then 1 else 0)) ≠ 1 at h
    rw [hZero0, hZero4] at h
    by_cases hA : u ∈ B 5 <;> by_cases hB : u ∈ B 6 <;> by_cases hE : u ∈ B 12 <;>
      simp [directions, mem_symmDiff, hA, hB, hE] at h ⊢
  have hK : B 12 ∆ B 15 ⊆ B 5 := by
    intro u hu
    by_contra hA
    have h := hNo 13 u
    rw [rowDegree_eq] at h
    change (directions (B 13) u).card +
      ((if u ∈ B 12 then 1 else 0) + (if u ∈ B 15 then 1 else 0) +
       (if u ∈ B 9 then 1 else 0) + (if u ∈ B 5 then 1 else 0)) ≠ 1 at h
    rw [hAeq, hZero13] at h
    rcases mem_symmDiff.mp hu with ⟨hE,hZ⟩ | ⟨hZ,hE⟩ <;>
      simp [directions, hA, hE, hZ] at h
  have hG : R 7 = oddBank (B 7) ∆ (B 5 ∆ B 6 ∆ B 15) := by
    have h := row_opposite_xor B R hParity 7
    change R 7 = oddBank (B 7) ∆ (B 6 ∆ B 5 ∆ B 3 ∆ B 15) at h
    rw [hZero3, show (B 6 ∆ B 5) ∆ (∅ : Finset (Q 5)) = B 6 ∆ B 5 from symmDiff_bot _] at h
    simpa [symmDiff_comm (B 6) (B 5)] using h
  have hF : R 14 = oddBank (B 14) ∆ (B 12 ∆ B 15) := by
    have h := row_opposite_xor B R hParity 14
    change R 14 = oddBank (B 14) ∆ (B 15 ∆ B 12 ∆ B 10 ∆ B 6) at h
    rw [hBeq, symmDiff_symmDiff_cancel_right, symmDiff_comm (B 15) (B 12)] at h
    exact h
  refine no_final_shape c (B 5) (B 6) (B 12) (B 15) hAstar hA hB hE
    hrow hK hProfile ?_ ?_
  · intro hcap
    obtain ⟨r, hr⟩ := hGstar hcap
    refine ⟨r, ?_⟩
    intro u hu
    rw [← hr] at hu ⊢
    have h := hRegular 7 u (by rwa [hG])
    rw [rowDegree_eq] at h
    change (directions (B 7) u).card +
      ((if u ∈ B 6 then 1 else 0) + (if u ∈ B 5 then 1 else 0) +
       (if u ∈ B 3 then 1 else 0) + (if u ∈ B 15 then 1 else 0)) = 3 at h
    have huA : u ∈ B 5 := by
      have hsub : B 5 ∆ B 6 ∆ B 15 ⊆ B 5 := by
        have he : B 5 ∆ B 6 ∆ B 15 = (B 5 ∩ B 6 ∩ B 12) ∆ (B 12 ∆ B 15) := by
          rw [← hrow, symmDiff_assoc (B 5 ∆ B 6), symmDiff_symmDiff_cancel_left]
        rw [he]
        exact symmDiff_subset_union.trans
          (union_subset (inter_subset_left.trans inter_subset_left) hK)
      by_cases hT : u ∈ B 5 ∆ B 6 ∆ B 15
      · exact hsub hT
      · -- If the correction is absent, only the full-star centre can be selected.
        rw [hr, oddBank_full_star r (by decide : Odd 5)] at hu
        obtain ⟨hu0, _⟩ := (mem_symmDiff.mp hu).resolve_right (fun h => hT h.1)
        have hur : u = r := mem_singleton.mp hu0
        subst u
        have hFull : directions (B 7) r = univ := by
          rw [hr]
          ext i
          simp only [mem_directions, mem_univ, iff_true]
          exact mem_image_of_mem _ (mem_univ _)
        rw [hFull, card_univ, Fintype.card_fin] at h
        omega
    rw [hZero3] at h
    by_cases hB : u ∈ B 6 <;> by_cases hZ : u ∈ B 15 <;>
      simp [mem_symmDiff, huA, hB, hZ] at h ⊢ <;> omega
  · intro hcap
    obtain ⟨r, hr⟩ := hFstar hcap
    refine ⟨r, ?_⟩
    intro u hu
    rw [← hr] at hu ⊢
    have h := hRegular 14 u (by rwa [hF])
    rw [rowDegree_eq] at h
    change (directions (B 14) u).card +
      ((if u ∈ B 15 then 1 else 0) + (if u ∈ B 12 then 1 else 0) +
       (if u ∈ B 10 then 1 else 0) + (if u ∈ B 6 then 1 else 0)) = 3 at h
    rw [hBeq] at h
    by_cases hB : u ∈ B 6 <;> by_cases hE : u ∈ B 12 <;> by_cases hZ : u ∈ B 15 <;>
      simp [mem_symmDiff, hB, hE, hZ] at h ⊢ <;> omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity
