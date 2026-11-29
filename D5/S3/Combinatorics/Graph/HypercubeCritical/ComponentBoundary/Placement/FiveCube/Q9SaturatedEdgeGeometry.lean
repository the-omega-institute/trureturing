/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SaturatedEdgeGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A saturated opposite pure edge has a local capacity on every inactive-square slice. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

/-! At a slice owned by `C`, the two chosen corners bound both opposite-parity
banks by separation, the degree bound and the absence of coordinate squares. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeGeometry

open Finset
local notation "cubeFlip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj flip_apply_same IsBalanced)
open BalancedCubeGirth (flip_comm no_selected_square)
open BalancedCubeComponentBoundary (directions mem_directions)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (sameFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private sameFibre_flip_both from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private two_flip_involutive from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance

private theorem opposite_corner_flips {n : ℕ} (x : Q n) (j k : Fin n) :
    cubeFlip (cubeFlip (cubeFlip x j) k) j = cubeFlip x k ∧
      cubeFlip (cubeFlip (cubeFlip x j) k) k = cubeFlip x j := by
  exact ⟨by rw [flip_comm (cubeFlip x j) k j, BalancedCriticalSpectrum.flip_flip], BalancedCriticalSpectrum.flip_flip _ _⟩

private theorem double_flip_comm {n : ℕ} (x : Q n) (j k l : Fin n) :
    cubeFlip (cubeFlip (cubeFlip x j) k) l = cubeFlip (cubeFlip (cubeFlip x l) j) k := by
  rw [flip_comm (cubeFlip x j) k l, flip_comm x j l]

open Classical in
/-- Let `x` and its double cubeFlip be the opposite corners on the owning side.
The chosen corner pair belongs to `C`, and `B` records the residual directions
whose neighbouring slices are owned by `C`. The two counts are the occupied
opposite corners on the owning side and, after flipping `j` and `i`, the
occupied opposite corners on the other side. -/
theorem owned_slice_opposite_capacity {n : ℕ} {C D : Finset (Q n)} (x : Q n)
    (i j k : Fin n) (A B : Finset (Fin n))
    (hjk : j ≠ k) (hjB : j ∉ B) (hkB : k ∉ B) (hBA : B ⊆ A)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube n).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hsquare : ∀ {u : Q n} {a b : Fin n}, a ≠ b → u ∈ C ∪ D →
      cubeFlip u a ∈ C ∪ D → cubeFlip u b ∈ C ∪ D → cubeFlip (cubeFlip u a) b ∉ C ∪ D)
    (hjC : cubeFlip x j ∈ C) (hkC : cubeFlip x k ∈ C)
    (hC : ∀ y ∈ ({x, cubeFlip (cubeFlip x j) k} : Finset (Q n)), ∀ l ∈ B, cubeFlip y l ∈ C)
    (hD : ∀ y ∈ ({x, cubeFlip (cubeFlip x j) k} : Finset (Q n)), ∀ l ∈ A \ B,
      cubeFlip (cubeFlip (cubeFlip y j) i) l ∈ D) :
    let P : Finset (Q n) := {x, cubeFlip (cubeFlip x j) k}
    (P.filter (fun y => y ∈ C ∪ D)).card ≤ (if B.card ≤ 1 then 1 else 0) ∧
      (P.filter (fun y => cubeFlip (cubeFlip y j) i ∈ C ∪ D)).card ≤
        (if B.card = A.card then 2 else 0) := by
  intro P
  have hcorners (y : Q n) (hy : y ∈ P) : cubeFlip y j ∈ C ∧ cubeFlip y k ∈ C := by
    change y ∈ ({x, cubeFlip (cubeFlip x j) k} : Finset (Q n)) at hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨hjC, hkC⟩
    · obtain rfl := mem_singleton.mp hy
      rw [(opposite_corner_flips x j k).1, (opposite_corner_flips x j k).2]
      exact ⟨hkC, hjC⟩
  have hleft (y : Q n) (hy : y ∈ P) (hyS : y ∈ C ∪ D) : B.card ≤ 1 := by
    have hsub : insert j (insert k B) ⊆ directions (C ∪ D) y := by
      intro l hl
      apply (mem_directions _ _ _).mpr
      rcases mem_insert.mp hl with rfl | hl
      · exact mem_union_left _ (hcorners y hy).1
      · rcases mem_insert.mp hl with rfl | hl
        · exact mem_union_left _ (hcorners y hy).2
        · exact mem_union_left _ (hC y hy l hl)
    have hcard := (card_le_card hsub).trans (hdeg y hyS)
    rw [card_insert_of_notMem (show j ∉ insert k B by simp [hjk, hjB]),
      card_insert_of_notMem hkB] at hcard
    omega
  have hright (y : Q n) (hy : y ∈ P) (hyS : cubeFlip (cubeFlip y j) i ∈ C ∪ D) :
      B.card = A.card := by
    have hyC : cubeFlip (cubeFlip y j) i ∈ C := (mem_union.mp hyS).resolve_right fun hyD =>
      hsep _ (hcorners y hy).1 _ hyD (flip_adj _ _)
    have hAB : A ⊆ B := by
      intro l hl
      by_contra hn
      exact hsep _ hyC _ (hD y hy l (mem_sdiff.mpr ⟨hl, hn⟩)) (flip_adj _ _)
    exact congrArg Finset.card (Subset.antisymm hBA hAB)
  constructor
  · by_cases hlow : B.card ≤ 1
    · rw [if_pos hlow]
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨hu, huS⟩ := mem_filter.mp hu
      obtain ⟨hv, hvS⟩ := mem_filter.mp hv
      have hno (hx : x ∈ C ∪ D) (hopp : cubeFlip (cubeFlip x j) k ∈ C ∪ D) : False :=
        hsquare hjk hx (mem_union_left _ hjC) (mem_union_left _ hkC) hopp
      change u ∈ ({x, cubeFlip (cubeFlip x j) k} : Finset (Q n)) at hu
      change v ∈ ({x, cubeFlip (cubeFlip x j) k} : Finset (Q n)) at hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact (hno huS hvS).elim
      · exact (hno hvS huS).elim
      · rfl
    · have he : P.filter (fun y => y ∈ C ∪ D) = ∅ :=
        filter_eq_empty_iff.mpr fun _ hy hyS => hlow (hleft _ hy hyS)
      rw [if_neg hlow, he, card_empty]
  · by_cases hfull : B.card = A.card
    · rw [if_pos hfull]
      calc
        _ ≤ P.card := card_filter_le _ _
        _ ≤ 2 := card_le_two
    · have he : P.filter (fun y => cubeFlip (cubeFlip y j) i ∈ C ∪ D) = ∅ :=
        filter_eq_empty_iff.mpr fun _ hy hyS => hfull (hright _ hy hyS)
      rw [if_neg hfull, he, card_empty]

open Classical in
/-- When the two chosen banks sum to sixteen, their transported union fills
the ambient bank, and each chosen bank is invariant under the inactive double cubeFlip. -/
theorem saturated_chosen_partition {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsat : (parityBank C (univ.map e) z b).card +
      (parityBank D (univ.map e) (cubeFlip z i) b).card = 16) :
    let A := univ.map e
    let L := parityBank C A z b
    let R := parityBank D A (cubeFlip z i) b
    let σ := fun x : Q 9 => cubeFlip (cubeFlip x j) k
    let τ := fun x : Q 9 => cubeFlip (cubeFlip x i) j
    let F := parityBank univ A (cubeFlip z i) b
    Disjoint (L.image τ) R ∧ L.image τ ∪ R = F ∧ L.image σ = L ∧ R.image σ = R := by
  intro A L R σ τ F
  have hpack := Q9PurePairInvariance.adjacent_fibre_orbit_packing b z e hi hj hk hmj hmk
  change Disjoint ((L ∪ L.image σ).image τ) (R ∪ R.image σ) ∧
    (L ∪ L.image σ).image τ ⊆ F ∧ R ∪ R.image σ ⊆ F ∧ F.card = 16 ∧
    L.card + R.card + (L \ L.image σ).card + (R \ R.image σ).card ≤ 16 at hpack
  obtain ⟨hdisj, hLF, hRF, hF, hsum⟩ := hpack
  change L.card + R.card = 16 at hsat
  have hclosed (U : Finset (Q 9)) (hU : (U \ U.image σ).card = 0) : U.image σ = U := by
    have hsub : U ⊆ U.image σ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hU)
    have hcard : (U.image σ).card = U.card :=
      card_image_of_injective U (two_flip_involutive j k).injective
    exact (eq_of_subset_of_card_le hsub hcard.le).symm
  have hL := hclosed L (by omega)
  have hR := hclosed R (by omega)
  simp only [hL, hR, union_self] at hdisj hLF hRF
  refine ⟨hdisj, eq_of_subset_of_card_le (union_subset hLF hRF) ?_, hL, hR⟩
  rw [card_union_of_disjoint hdisj,
    card_image_of_injective L (two_flip_involutive i j).injective, hsat, hF]

open Classical in
/-- An opposite-parity representative on the left determines the owner of
its square. The left chosen corners are its single inactive flips. The right
chosen corners are the transverse flips of its two opposite corners. -/
theorem saturated_slice_ownership {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsat : (parityBank C (univ.map e) z b).card +
      (parityBank D (univ.map e) (cubeFlip z i) b).card = 16)
    {x : Q 9} (hx : sameFibre (univ.map e) z x) (hxb : parity x = !b) :
    (cubeFlip x j ∈ C ∧ cubeFlip x k ∈ C) ∨
      (cubeFlip x j ∉ C ∧ cubeFlip x i ∈ D ∧ cubeFlip (cubeFlip (cubeFlip x j) k) i ∈ D) := by
  let A := univ.map e
  let L := parityBank C A z b
  let R := parityBank D A (cubeFlip z i) b
  let σ := fun x : Q 9 => cubeFlip (cubeFlip x j) k
  let τ := fun x : Q 9 => cubeFlip (cubeFlip x i) j
  let F := parityBank univ A (cubeFlip z i) b
  have hpart := saturated_chosen_partition b z e hi hj hk hmj hmk hsat
  change Disjoint (L.image τ) R ∧ L.image τ ∪ R = F ∧
    L.image σ = L ∧ R.image σ = R at hpart
  obtain ⟨hdisj, hcover, hL, hR⟩ := hpart
  have hfj : sameFibre A z (cubeFlip x j) :=
    fun l hl => (flip_same_fibre (z := x) hj l hl).trans (hx l hl)
  have hpj : parity (cubeFlip x j) = b := by rw [parity_flip, hxb, Bool.not_not]
  have hpi : parity (cubeFlip x i) = b := by rw [parity_flip, hxb, Bool.not_not]
  have hτ : τ (cubeFlip x j) = cubeFlip x i := by
    change cubeFlip (cubeFlip (cubeFlip x j) i) j = cubeFlip x i
    rw [flip_comm x j i, BalancedCriticalSpectrum.flip_flip]
  have hmem : cubeFlip x i ∈ L.image τ ∪ R := by
    rw [hcover]
    exact mem_parityBank.mpr ⟨mem_univ _, sameFibre_flip_both hx i, hpi⟩
  rcases mem_union.mp hmem with hleft | hright
  · obtain ⟨u, huL, hu⟩ := mem_image.mp hleft
    have he : u = cubeFlip x j := (two_flip_involutive i j).injective (hu.trans hτ.symm)
    subst u
    have hkL : cubeFlip x k ∈ L := by
      rw [← hL]
      exact mem_image.mpr ⟨cubeFlip x j, huL, by simp [σ, BalancedCriticalSpectrum.flip_flip]⟩
    exact Or.inl ⟨(mem_parityBank.mp huL).1, (mem_parityBank.mp hkL).1⟩
  · refine Or.inr ⟨?_, (mem_parityBank.mp hright).1, ?_⟩
    · intro hjC
      have hjL : cubeFlip x j ∈ L := mem_parityBank.mpr ⟨hjC, hfj, hpj⟩
      exact disjoint_left.mp hdisj (mem_image.mpr ⟨cubeFlip x j, hjL, hτ⟩) hright
    · have hkR : σ (cubeFlip x i) ∈ R := by
        rw [← hR]
        exact mem_image_of_mem σ hright
      have he : σ (cubeFlip x i) = cubeFlip (cubeFlip (cubeFlip x j) k) i := by
        change cubeFlip (cubeFlip (cubeFlip x i) j) k = _
        rw [flip_comm x i j, flip_comm (cubeFlip x j) i k]
      rw [he] at hkR
      exact (mem_parityBank.mp hkR).1

open Classical in
/-- At a `C`-owned saturated slice, its opposite corners on both sides
contribute at most the sum of the owning-side and other-side capacities.
The degree counts same-owner neighbours along the three residual axes. -/
theorem saturated_owned_slice_capacity {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsat : (parityBank C (univ.map e) z b).card +
      (parityBank D (univ.map e) (cubeFlip z i) b).card = 16)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D))
    {x : Q 9} (hx : sameFibre (univ.map e) z x) (hxb : parity x = !b)
    (hjC : cubeFlip x j ∈ C) :
    let E := univ.map e \ ({j, k} : Finset (Fin 9))
    let d := (E.filter (fun l => cubeFlip x l ∈ C)).card
    let P : Finset (Q 9) := {x, cubeFlip (cubeFlip x j) k}
    (P.filter (fun y => y ∈ C ∪ D)).card +
        (P.filter (fun y => cubeFlip (cubeFlip y j) i ∈ C ∪ D)).card ≤
      (if d ≤ 1 then 1 else 0) + (if d = 3 then 2 else 0) := by
  intro E d P
  let A := univ.map e
  let B := E.filter (fun l => cubeFlip x l ∈ C)
  let σ := fun y : Q 9 => cubeFlip (cubeFlip y j) k
  have hkeep {y : Q 9} (hy : sameFibre A z y) {l : Fin 9} (hl : l ∈ A) :
      sameFibre A z (cubeFlip y l) :=
    fun a ha => (flip_same_fibre (z := y) hl a ha).trans (hy a ha)
  have hσf : sameFibre A z (σ x) := hkeep (hkeep hx hj) hk
  have hσb : parity (σ x) = !b := by simp only [σ, parity_flip, Bool.not_not, hxb]
  have hkC : cubeFlip x k ∈ C := by
    rcases saturated_slice_ownership b z e hi hj hk hmj hmk hsat hx hxb with h | h
    · exact h.2
    · exact (h.1 hjC).elim
  have hneighbour {y : Q 9} (hy : sameFibre A z y) (hyb : parity y = !b)
      {l : Fin 9} (hl : l ∈ E) :
      (cubeFlip y l ∈ C ∧ cubeFlip (σ y) l ∈ C) ∨
        (cubeFlip y l ∉ C ∧ cubeFlip (cubeFlip (cubeFlip y j) i) l ∈ D) := by
    let w := cubeFlip (cubeFlip y l) j
    have hw : sameFibre A z w := hkeep (hkeep hy (mem_sdiff.mp hl).1) hj
    have hwb : parity w = !b := by simp only [w, parity_flip, Bool.not_not, hyb]
    rcases saturated_slice_ownership b z e hi hj hk hmj hmk hsat hw hwb with h | h
    · exact Or.inl ⟨by simpa only [w, BalancedCriticalSpectrum.flip_flip] using h.1,
        by simpa only [w, σ, double_flip_comm y j k l] using h.2⟩
    · exact Or.inr ⟨by simpa only [w, BalancedCriticalSpectrum.flip_flip] using h.1,
        by simpa only [w, double_flip_comm y j i l] using h.2.1⟩
  have hC (y : Q 9) (hy : y ∈ P) (l : Fin 9) (hl : l ∈ B) : cubeFlip y l ∈ C := by
    obtain ⟨hle, hlC⟩ := mem_filter.mp hl
    change y ∈ ({x, σ x} : Finset (Q 9)) at hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hlC
    · obtain rfl := mem_singleton.mp hy
      rcases hneighbour hx hxb hle with h | h
      · exact h.2
      · exact (h.1 hlC).elim
  have hD (y : Q 9) (hy : y ∈ P) (l : Fin 9) (hl : l ∈ E \ B) :
      cubeFlip (cubeFlip (cubeFlip y j) i) l ∈ D := by
    obtain ⟨hle, hln⟩ := mem_sdiff.mp hl
    have hn : cubeFlip x l ∉ C := fun h => hln (mem_filter.mpr ⟨hle, h⟩)
    change y ∈ ({x, σ x} : Finset (Q 9)) at hy
    rcases mem_insert.mp hy with rfl | hy
    · rcases hneighbour hx hxb hle with h | h
      · exact (hn h.1).elim
      · exact h.2
    · obtain rfl := mem_singleton.mp hy
      rcases hneighbour hσf hσb hle with h | h
      · have hσ : σ (σ x) = x := two_flip_involutive j k x
        exact (hn (by simpa only [hσ] using h.2)).elim
      · exact h.2
  have hjE : j ∉ E := fun h => (mem_sdiff.mp h).2 (by simp)
  have hkE : k ∉ E := fun h => (mem_sdiff.mp h).2 (by simp)
  have hE : E.card = 3 := by
    have hsub : ({j, k} : Finset (Fin 9)) ⊆ A := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hj
      · exact hk
    change (A \ ({j, k} : Finset (Fin 9))).card = 3
    rw [card_sdiff_of_subset hsub, card_pair hjk] <;> simp [A]
  obtain ⟨hleft, hright⟩ := owned_slice_opposite_capacity x i j k E B hjk
    (fun h => hjE (mem_filter.mp h).1) (fun h => hkE (mem_filter.mp h).1)
    (filter_subset _ _) hsep hdeg (no_selected_square hbal) hjC hkC hC hD
  rw [hE] at hright
  exact Nat.add_le_add hleft hright

open Classical in
/-- Projection to the three residual coordinates is onto at either fixed
parity, and its preimages within the fibre are exactly the inactive pairs. -/
theorem residual_slice {A : Finset (Fin 9)} (z : Q 9) (b : Bool)
    {j k : Fin 9} (hjk : j ≠ k) (hj : j ∈ A) (hk : k ∈ A) (f : Fin 3 ↪ Fin 9)
    (hf : univ.map f = A \ ({j, k} : Finset (Fin 9))) (r : Q 3) :
    ∃ x : Q 9, sameFibre A z x ∧ parity x = b ∧ x ∘ f = r ∧
      ∀ y : Q 9, (sameFibre A z y ∧ parity y = b ∧ y ∘ f = r) ↔
        y = x ∨ y = cubeFlip (cubeFlip x j) k := by
  have hres (t : Fin 3) : f t ∈ A ∧ f t ≠ j ∧ f t ≠ k := by
    have ht := mem_map_of_mem f (mem_univ t)
    rw [hf] at ht
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ht
    exact ⟨ha, fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩
  let w : Q 9 := fun l => if h : ∃ t, f t = l then r (Classical.choose h) else z l
  have hw : sameFibre A z w := by
    intro l hl
    have hn : ¬ ∃ t, f t = l := by
      rintro ⟨t, rfl⟩
      exact hl (hres t).1
    simp only [w, dif_neg hn]
  have hwr : w ∘ f = r := by
    funext t
    have ht : ∃ u, f u = f t := ⟨t, rfl⟩
    have he : Classical.choose ht = t := f.injective (Classical.choose_spec ht)
    change w (f t) = r t
    simp only [w, dif_pos ht, he]
  obtain ⟨x, hx, hxb, hxr⟩ : ∃ x : Q 9, sameFibre A z x ∧ parity x = b ∧ x ∘ f = r := by
    by_cases hb : parity w = b
    · exact ⟨w, hw, hb, hwr⟩
    · refine ⟨cubeFlip w k, fun l hl => (flip_same_fibre (z := w) hk l hl).trans (hw l hl),
        by rw [parity_flip, Bool.eq_not_of_ne hb, Bool.not_not], ?_⟩
      funext t
      change cubeFlip w k (f t) = r t
      rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (hres t).2.2]
      exact congrFun hwr t
  refine ⟨x, hx, hxb, hxr, ?_⟩
  intro y
  constructor
  · rintro ⟨hy, hyb, hyr⟩
    have hoff (l : Fin 9) (hlj : l ≠ j) (hlk : l ≠ k) : y l = x l := by
      by_cases hl : l ∈ A
      · have hl' : l ∈ univ.map f := by
          rw [hf]
          exact mem_sdiff.mpr ⟨hl, by simp [hlj, hlk]⟩
        obtain ⟨t, _, rfl⟩ := mem_map.mp hl'
        exact congrFun (hyr.trans hxr.symm) t
      · exact (hy l hl).trans (hx l hl).symm
    have hsingle {a b' : Fin 9} (ha : y a ≠ x a) (hb' : y b' = x b')
        (ho : ∀ l, l ≠ a → l ≠ b' → y l = x l) : False := by
      have he : y = cubeFlip x a := by
        funext l
        by_cases hla : l = a
        · subst l
          rw [flip_apply_same]
          exact Bool.eq_not_of_ne ha
        · rw [BalancedCriticalSpectrum.flip, Function.update_of_ne hla]
          by_cases hlb : l = b'
          · rwa [hlb]
          · exact ho l hla hlb
      rw [he, parity_flip, hxb] at hyb
      exact (Bool.not_eq_self b).mp hyb
    by_cases hj' : y j = x j <;> by_cases hk' : y k = x k
    · left
      funext l
      by_cases hlj : l = j
      · rwa [hlj]
      · by_cases hlk : l = k
        · rwa [hlk]
        · exact hoff l hlj hlk
    · exact (hsingle hk' hj' (fun l hlk hlj => hoff l hlj hlk)).elim
    · exact (hsingle hj' hk' hoff).elim
    · right
      funext l
      by_cases hlj : l = j
      · subst l
        change y j = cubeFlip (cubeFlip x j) k j
        rw [show cubeFlip (cubeFlip x j) k j = cubeFlip x j j from Function.update_of_ne hjk _ _,
          flip_apply_same]
        exact Bool.eq_not_of_ne hj'
      · by_cases hlk : l = k
        · subst l
          rw [flip_apply_same,
            show cubeFlip x j k = x k from Function.update_of_ne hjk.symm _ _]
          exact Bool.eq_not_of_ne hk'
        · simpa only [BalancedCriticalSpectrum.flip, Function.update_of_ne hlj, Function.update_of_ne hlk] using
            hoff l hlj hlk
  · rintro (rfl | rfl)
    · exact ⟨hx, hxb, hxr⟩
    · refine ⟨fun l hl => (flip_same_fibre (z := cubeFlip x j) hk l hl).trans
        ((flip_same_fibre (z := x) hj l hl).trans (hx l hl)),
        by rw [parity_flip, parity_flip, Bool.not_not, hxb], ?_⟩
      funext t
      change cubeFlip (cubeFlip x j) k (f t) = r t
      simpa only [Function.comp_apply, BalancedCriticalSpectrum.flip, Function.update_of_ne (hres t).2.1,
        Function.update_of_ne (hres t).2.2] using congrFun hxr t

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeGeometry
