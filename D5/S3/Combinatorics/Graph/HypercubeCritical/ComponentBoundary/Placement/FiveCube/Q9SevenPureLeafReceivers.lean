/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureLeafReceivers
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fibre with joint occupancy twenty-nine receives at most two edges from any transverse direction. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedPureFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile

/-! Transverse reception in a five-axis fibre at joint occupancy twenty-nine. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEdgeProfile

open Finset
open scoped BigOperators symmDiff
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (freeEdges)
open HuangThreeColumnIntegrality
  (neighbors mem_neighbors common_neighbors_card_le_two triple_common_neighbor)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private off_axis from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private theorem neighbor_mem_symm {n : ℕ} {u v : Finset (Fin n)} (h : u ∈ neighbors v) :
    v ∈ neighbors u := by
  rw [mem_neighbors, symmDiff_comm]
  exact mem_neighbors.mp h

private theorem hole_inter_le_two {n : ℕ} (H : Finset (Finset (Fin n)))
    {x y : Finset (Fin n)} (hxy : x ≠ y) :
    ((H ∩ neighbors x) ∩ (H ∩ neighbors y)).card ≤ 2 := by
  have hsub : (H ∩ neighbors x) ∩ (H ∩ neighbors y) ⊆ neighbors x ∩ neighbors y :=
    inter_subset_inter inter_subset_right inter_subset_right
  exact (card_le_card hsub).trans (common_neighbors_card_le_two hxy)

/-- With four holes and three distinct triple centres, at most four vertices
can see a pair of holes. -/
private theorem four_holes_pair_centres {n : ℕ} (H R W : Finset (Finset (Fin n)))
    (hH : H.card = 4) (hR : ∀ v ∈ R, 2 ≤ (H ∩ neighbors v).card)
    (hW : ∀ v ∈ W, 3 ≤ (H ∩ neighbors v).card) (hthree : 2 < W.card) :
    R.card ≤ 4 := by
  classical
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hthree
  let N (v : Finset (Fin n)) := H ∩ neighbors v
  have hNsub (v : Finset (Fin n)) : N v ⊆ H := inter_subset_left
  have homit {v w : Finset (Fin n)} (hv : v ∈ W) (hw : w ∈ W) (hvw : v ≠ w) :
      ∃ a ∈ H, N v = H.erase a := by
    have hlt : (N v).card < H.card := by
      by_contra! h
      have he := eq_of_subset_of_card_le (hNsub v) h
      have hb := hole_inter_le_two H hvw
      change (N v ∩ N w).card ≤ 2 at hb
      rw [he, inter_eq_right.mpr (hNsub w)] at hb
      have hw' : 3 ≤ (N w).card := hW w hw
      omega
    obtain ⟨a, haH, haN⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hsub : N v ⊆ H.erase a := by
      intro u hu
      exact mem_erase.mpr ⟨fun h => haN (h ▸ hu), hNsub v hu⟩
    refine ⟨a, haH, eq_of_subset_of_card_le hsub ?_⟩
    rw [card_erase_of_mem haH, hH]
    exact hW v hv
  obtain ⟨a, ha, hxa⟩ := homit hx hy hxy
  obtain ⟨b, hb, hyb⟩ := homit hy hx hxy.symm
  obtain ⟨c, hc, hzc⟩ := homit hz hx hxz.symm
  have hdistinct {v w u u' : Finset (Fin n)} (hv : v ∈ W) (hvw : v ≠ w)
      (he : N v = H.erase u) (he' : N w = H.erase u') : u ≠ u' := by
    intro h
    have heq : N v = N w := by rw [he, he', h]
    have hcap := hole_inter_le_two H hvw
    change (N v ∩ N w).card ≤ 2 at hcap
    rw [← heq, inter_self] at hcap
    have hv' : 3 ≤ (N v).card := hW v hv
    omega
  have hab := hdistinct hx hxy hxa hyb
  have hac := hdistinct hx hxz hxa hzc
  have hbc := hdistinct hy hyz hyb hzc
  have hadj {v u r : Finset (Fin n)} (he : N v = H.erase r)
      (hu : u ∈ H) (hne : u ≠ r) : v ∈ neighbors u := by
    have hm : u ∈ N v := by
      rw [he]
      exact mem_erase.mpr ⟨hne, hu⟩
    exact neighbor_mem_symm (mem_inter.mp hm).2
  have hmiss {v u : Finset (Fin n)} (he : N v = H.erase u)
      (hu : u ∈ H) : v ∉ neighbors u := by
    intro h
    have hm : u ∈ N v := mem_inter.mpr ⟨hu, neighbor_mem_symm h⟩
    rw [he] at hm
    exact (mem_erase.mp hm).1 rfl
  obtain ⟨t, hta, htb, htc⟩ := triple_common_neighbor hab hac hbc
    ⟨z, mem_inter.mpr ⟨hadj hzc ha hac, hadj hzc hb hbc⟩⟩
    ⟨y, mem_inter.mpr ⟨hadj hyb ha hab, hadj hyb hc hbc.symm⟩⟩
    ⟨x, mem_inter.mpr ⟨hadj hxa hb hab.symm, hadj hxa hc hac.symm⟩⟩
  have htx : t ≠ x := fun h => hmiss hxa ha (h ▸ hta)
  have hty : t ≠ y := fun h => hmiss hyb hb (h ▸ htb)
  have htz : t ≠ z := fun h => hmiss hzc hc (h ▸ htc)
  let C : Finset (Finset (Fin n)) := {t, x, y, z}
  have hC : C.card = 4 := card_eq_four.mpr ⟨t, x, y, z, htx, hty, htz, hxy, hxz, hyz, rfl⟩
  -- Each hole misses at most one of the four centres.
  let omitted (u : Finset (Fin n)) := if u = a then x else if u = b then y else if u = c then z else t
  have hcover (u : Finset (Fin n)) (hu : u ∈ H) : C.erase (omitted u) ⊆ neighbors u := by
    intro v hv
    obtain ⟨hne, hm⟩ := mem_erase.mp hv
    simp only [C, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rcases eq_or_ne u a with rfl | hua
      · exact hta
      rcases eq_or_ne u b with rfl | hub
      · exact htb
      rcases eq_or_ne u c with rfl | huc
      · exact htc
      exact (hne (by simp [omitted, hua, hub, huc])).elim
    · exact hadj hxa hu (fun h => hne (by simp [omitted, h]))
    · exact hadj hyb hu (fun h => hne (by simp [omitted, h, hab.symm]))
    · exact hadj hzc hu (fun h => hne (by simp [omitted, h, hac.symm, hbc.symm]))
  have hsub : R ⊆ C := by
    intro v hv
    obtain ⟨u, w, hu, hw, huw⟩ := one_lt_card_iff.mp (hR v hv)
    let D := (C.erase (omitted u)).erase (omitted w)
    have hD : 2 ≤ D.card := by
      have h₁ := pred_card_le_card_erase (s := C) (a := omitted u)
      have h₂ := pred_card_le_card_erase (s := C.erase (omitted u)) (a := omitted w)
      change _ ≤ D.card at h₂
      omega
    by_contra hvC
    have hvD : v ∉ D := fun h => hvC (mem_erase.mp (mem_erase.mp h).2).2
    have hpair : insert v D ⊆ neighbors u ∩ neighbors w := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_inter.mpr
          ⟨neighbor_mem_symm (mem_inter.mp hu).2, neighbor_mem_symm (mem_inter.mp hw).2⟩
      · obtain ⟨hn, hq'⟩ := mem_erase.mp hq
        exact mem_inter.mpr ⟨hcover u (mem_inter.mp hu).1 hq',
          hcover w (mem_inter.mp hw).1 (mem_erase.mpr ⟨hn, (mem_erase.mp hq').2⟩)⟩
    have hcap := (card_le_card hpair).trans (common_neighbors_card_le_two huw)
    rw [card_insert_of_notMem hvD] at hcap
    omega
  exact (card_le_card hsub).trans hC.le

/-- If the chosen bank size plus the total fibre size is twenty-nine and the
total is at most seventeen, at most two edges enter the opposite bank along
any one transverse axis. -/
theorem incoming_le_two_of_joint_eq_twenty_nine
    (S : Finset (Q 9)) (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (b : Bool) (p : Q 4) (i : Fin 4) :
    let L := bank S g b p
    let R := bank S g (!b) p
    let T := L.card + R.card
    L.card + T = 29 → T ≤ 17 → transverseEdgeCount S g b (BalancedCriticalSpectrum.flip p i) i ≤ 2 := by
  classical
  intro L R T hJ hT
  have htotal : T = L.card + R.card := rfl
  have hLmin : 12 ≤ L.card := by omega
  let A := univ.map e
  let split := fibreCoordinates g e hcover
  let z := split.symm (p, fun _ => false)
  have hzpair : split z = (p, fun _ => false) := split.apply_symm_apply _
  have hz : z ∘ g = p := congrArg Prod.fst hzpair
  rw [transverseEdgeCount_reverse S g b (BalancedCriticalSpectrum.flip p i) i, BalancedCriticalSpectrum.flip_flip]
  by_cases h14 : L.card = 14
  · have hLbank : L = parityBank S A z b := bank_eq_parityBank S g e hcover b p hz
    have hRbank : R = parityBank S A z (!b) := bank_eq_parityBank S g e hcover (!b) p hz
    have hfree := Q9SaturatedPureFibre.three_mul_opposite_card_le_of_chosen_fourteen
      S b z e ((congrArg Finset.card hLbank).symm.trans h14)
    change 3 * (parityBank S A z (!b)).card ≤ (freeEdges S (parityBank S A z b) A).card at hfree
    rw [freeEdges_card_flip S S A z b, ← hRbank] at hfree
    have hsum := sum_transverseEdgeCount_add_freeEdges S hreg g e hcover (!b) p
    change (∑ j : Fin 4, transverseEdgeCount S g (!b) p j) +
      (freeEdges S R A).card = 3 * R.card at hsum
    have hi : transverseEdgeCount S g (!b) p i ≤
        ∑ j : Fin 4, transverseEdgeCount S g (!b) p j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  let F := bank univ g b p
  let enc := cubeFinsetEquiv 9
  let H := (F \ L).map enc.toEmbedding
  have hF : F.card = 16 := by
    change (bank univ g b p).card = 16
    rw [bank_eq_parityBank univ g e hcover b p hz]
    exact five_axis_parity_fibre_card e z b
  have hLF : L ⊆ F := by
    intro x hx
    obtain ⟨_, hb, hp⟩ := mem_bank.mp hx
    exact mem_bank.mpr ⟨mem_univ _, hb, hp⟩
  have hH : H.card + L.card = 16 := by
    change ((F \ L).map enc.toEmbedding).card + L.card = 16
    rw [card_map, card_sdiff_add_card_eq_card hLF, hF]
  let G (y : Q 9) := A.filter (fun j => BalancedCriticalSpectrum.flip y j ∈ S)
  let K (y : Q 9) := A.filter (fun j => BalancedCriticalSpectrum.flip y j ∉ S)
  have hpart (y : Q 9) : (G y).card + (K y).card = 5 := by
    calc
      _ = A.card := card_filter_add_card_filter_not _
      _ = 5 := by simp [A]
  have hG (y : Q 9) : G y ⊆ directions S y :=
    fun j hj => (mem_directions S y j).mpr (mem_filter.mp hj).2
  have hholes (y : Q 9) (hy : y ∈ R) : (K y).card ≤ (H ∩ neighbors (enc y)).card := by
    obtain ⟨_, hypar, hyp⟩ := mem_bank.mp hy
    apply card_le_card_of_injOn (fun j => enc (BalancedCriticalSpectrum.flip y j))
    · intro j hj
      have hj' : j ∈ K y := hj
      obtain ⟨hjA, hjS⟩ := mem_filter.mp hj'
      have hp : BalancedCriticalSpectrum.flip y j ∘ g = p := by
        rw [← hyp]
        obtain ⟨k, _, rfl⟩ := mem_map.mp hjA
        funext l
        simp [BalancedCriticalSpectrum.flip, off_axis g e hcover l k]
      have hf : BalancedCriticalSpectrum.flip y j ∈ F :=
        mem_bank.mpr ⟨mem_univ _, by rw [parity_flip, hypar, Bool.not_not], hp⟩
      have hn : BalancedCriticalSpectrum.flip y j ∉ L := fun h => hjS (mem_bank.mp h).1
      exact mem_inter.mpr ⟨mem_map.mpr ⟨_, mem_sdiff.mpr ⟨hf, hn⟩, rfl⟩,
        mem_image.mpr ⟨j, mem_univ _, (cubeFinsetEquiv_flip y j).symm⟩⟩
    · exact (enc.injective.comp (flip_injective y)).injOn
  rw [transverseEdgeCount_eq_card_filter]
  let W := (R.filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∈ S)).map enc.toEmbedding
  have hWcard : W.card = (R.filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∈ S)).card := card_map _
  change (R.filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∈ S)).card ≤ 2
  rw [← hWcard]
  have hW (v : Finset (Fin 9)) (hv : v ∈ W) : 3 ≤ (H ∩ neighbors v).card := by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    obtain ⟨hyR, hyflip⟩ := mem_filter.mp hy
    have hiG : g i ∉ G y := fun h => (hcover _).mpr ⟨i, rfl⟩ (mem_filter.mp h).1
    have hsub : insert (g i) (G y) ⊆ directions S y :=
      insert_subset_iff.mpr ⟨(mem_directions S y (g i)).mpr hyflip, hG y⟩
    have hcap := card_le_card hsub
    rw [card_insert_of_notMem hiG, hreg y (mem_bank.mp hyR).1] at hcap
    have h := hpart y
    exact (show 3 ≤ (K y).card by omega).trans (hholes y hyR)
  by_cases hsmall : H.card ≤ 3
  · have hcard : W.card ≤ 1 := by
      apply card_le_one.mpr
      intro v hv w hw
      by_contra hne
      have hall (u : Finset (Fin 9)) (hu : u ∈ W) : H ∩ neighbors u = H :=
        eq_of_subset_of_card_le inter_subset_left (hsmall.trans (hW u hu))
      have hcap := hole_inter_le_two H hne
      rw [hall v hv, hall w hw, inter_self] at hcap
      have h := hW v hv
      rw [hall v hv] at h
      omega
    omega
  have hfour : H.card = 4 := by omega
  let Opp := R.map enc.toEmbedding
  have hOppcard : Opp.card = 5 := by
    change (R.map enc.toEmbedding).card = 5
    rw [card_map]
    omega
  have hOpp (v : Finset (Fin 9)) (hv : v ∈ Opp) : 2 ≤ (H ∩ neighbors v).card := by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have hcap := card_le_card (hG y)
    rw [hreg y (mem_bank.mp hy).1] at hcap
    have h := hpart y
    exact (show 2 ≤ (K y).card by omega).trans (hholes y hy)
  by_contra! hthree
  have h := four_holes_pair_centres H Opp W hfour hOpp hW hthree
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEdgeProfile
