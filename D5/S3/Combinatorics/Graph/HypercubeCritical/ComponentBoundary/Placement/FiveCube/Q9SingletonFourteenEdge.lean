/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SingletonFourteenEdge
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two holes next to a singleton bound the opposite banks on both endpoints. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedPureFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SingletonFourteenEdge

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open BalancedCubeGirth (flip_comm)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private sameFibre_flip_both from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

open Classical in
/-- A chosen low vertex and fourteen chosen high vertices bound the opposite banks
on both sides of the transverse edge. -/
theorem singleton_fourteen_opposite_caps {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    {x : Q 9} (hx : x ∈ parityBank C (univ.map e) z b)
    (h14 : (parityBank D (univ.map e) (flip z i) b).card = 14) :
    let A := univ.map e
    (parityBank C A z (!b)).card ≤ 2 ∧
      (parityBank D A z (!b)).card ≤ 11 ∧
      (parityBank (C ∪ D) A (flip z i) (!b)).card ≤ 1 := by
  intro A
  let L := parityBank C A z b
  let R := parityBank D A (flip z i) b
  let F := parityBank univ A (flip z i) b
  let σ := fun u : Q 9 => flip (flip u j) k
  let τ := fun u : Q 9 => flip (flip u i) j
  let T := (L ∪ L.image σ).image τ
  let q := flip x i
  let H : Finset (Q 9) := {flip q j, flip q k}
  have hA : A.card = 5 := by simp [A]
  change R.card = 14 at h14
  obtain ⟨hxC, hxF, hxb⟩ := mem_parityBank.mp hx
  have hkeep {w y : Q 9} (hy : sameFibre A w y) {l : Fin 9} (hl : l ∈ A) :
      sameFibre A w (flip y l) :=
    fun a ha => (flip_same_fibre (z := y) hl a ha).trans (hy a ha)
  have hpack := Q9PurePairInvariance.adjacent_fibre_orbit_packing b z e hi hj hk hmj hmk
  have hdisj : Disjoint T (R ∪ R.image σ) := hpack.1
  have hTF : T ⊆ F := hpack.2.1
  have hRF : R ⊆ F := fun _ hy => hpack.2.2.1 (mem_union_left _ hy)
  have hF : F.card = 16 := hpack.2.2.2.1
  have hne : flip q j ≠ flip q k := (flip_injective q).ne hjk
  have hH : H.card = 2 := card_pair hne
  have hjT : flip q j ∈ T := mem_image.mpr ⟨x, mem_union_left _ hx, rfl⟩
  have hkT : flip q k ∈ T := by
    refine mem_image.mpr ⟨σ x, mem_union_right _ (mem_image_of_mem σ hx), ?_⟩
    change flip (flip (flip (flip x j) k) i) j = flip (flip x i) k
    rw [flip_comm (flip x j) k i, flip_comm x j i,
      flip_comm (flip (flip x i) j) k j, BalancedCriticalSpectrum.flip_flip]
  have hHT : H ⊆ T := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hjT
    · obtain rfl := mem_singleton.mp hy
      exact hkT
  have hHF : H ⊆ F := fun _ hy => hTF (hHT hy)
  have hbank : R = F \ H := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_sdiff.mpr ⟨hRF hy, fun hh =>
        disjoint_left.mp hdisj (hHT hh) (mem_union_left _ hy)⟩
    · simp [card_sdiff_of_subset hHF, hF, hH, h14]
  have hole_of_not_D {y : Q 9} (hy : y ∈ F) (hyD : y ∉ D) : y ∈ H := by
    by_contra hh
    have hyR : y ∈ R := by rw [hbank]; exact mem_sdiff.mpr ⟨hy, hh⟩
    exact hyD (mem_parityBank.mp hyR).1
  refine ⟨?_, ?_, ?_⟩
  · -- Match the low C bank along the transverse direction into the two holes.
    rw [← hH]
    apply card_le_card_of_injOn (fun y => flip y i)
    · intro y hy
      obtain ⟨hyC, hyF, hyb⟩ := mem_parityBank.mp hy
      exact hole_of_not_D
        (mem_parityBank.mpr ⟨mem_univ _, sameFibre_flip_both hyF i,
          by rw [parity_flip, hyb, Bool.not_not]⟩)
        (fun h => hsep _ hyC _ h (flip_adj y i))
    · have hflip : Function.Involutive (fun y : Q 9 => flip y i) :=
        fun y => BalancedCriticalSpectrum.flip_flip y i
      exact hflip.injective.injOn
  · -- The five free neighbours of x occupy forbidden slots in the low D bank.
    let U := parityBank univ A z (!b)
    let N := A.image (flip x)
    have hNU : N ⊆ U := by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
      exact mem_parityBank.mpr ⟨mem_univ _, hkeep hxF hl, by rw [parity_flip, hxb]⟩
    have hN : N.card = 5 := (card_image_of_injective A (flip_injective x)).trans hA
    have hU : U.card = 16 := five_axis_parity_fibre_card e z (!b)
    have hsub : parityBank D A z (!b) ⊆ U \ N := by
      intro y hy
      obtain ⟨hyD, hyF, hyb⟩ := mem_parityBank.mp hy
      refine mem_sdiff.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, hyF, hyb⟩, ?_⟩
      rintro hyN
      obtain ⟨l, _, rfl⟩ := mem_image.mp hyN
      exact hsep _ hxC _ hyD (flip_adj x l)
    calc
      _ ≤ (U \ N).card := card_le_card hsub
      _ = 11 := by rw [card_sdiff_of_subset hNU, hU, hN]
  · -- Each selected high opposite vertex sees both holes.
    let V := parityBank (C ∪ D) A (flip z i) (!b)
    let enc := cubeFinsetEquiv 9
    let B := neighbors (enc (flip q j)) ∩ neighbors (enc (flip q k))
    have enc_flip (y : Q 9) (l : Fin 9) : enc (flip y l) ∈ neighbors (enc y) :=
      mem_image.mpr ⟨l, mem_univ _, (cubeFinsetEquiv_flip y l).symm⟩
    have hV (y : Q 9) (hy : y ∈ V) : y ∈ D ∧ enc y ∈ B := by
      obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
      let G := A.filter fun l => flip y l ∈ D
      let K := A.filter fun l => flip y l ∉ D
      have hpart : G.card + K.card = 5 :=
        (card_filter_add_card_filter_not (s := A) (fun l => flip y l ∈ D)).trans hA
      have hG : G ⊆ directions (C ∪ D) y := fun l hl =>
        (mem_directions _ _ _).mpr (mem_union_right _ (mem_filter.mp hl).2)
      have hcap := (card_le_card hG).trans (hdeg y hyS)
      have hK : K.image (flip y) ⊆ H := by
        intro v hv
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
        obtain ⟨hlA, hlD⟩ := mem_filter.mp hl
        exact hole_of_not_D
          (mem_parityBank.mpr ⟨mem_univ _, hkeep hyF hlA,
            by rw [parity_flip, hyb, Bool.not_not]⟩) hlD
      have hKcard : (K.image (flip y)).card = K.card :=
        card_image_of_injective K (flip_injective y)
      have hKle := card_le_card hK
      rw [hKcard, hH] at hKle
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < G.card by omega)
      have hyD : y ∈ D := (mem_union.mp hyS).resolve_left fun hyC =>
        hsep _ hyC _ (mem_filter.mp hl).2 (flip_adj y l)
      have hKH : K.image (flip y) = H :=
        eq_of_subset_of_card_le hK (by rw [hKcard, hH]; omega)
      have hnear {v : Q 9} (hv : v ∈ H) : enc y ∈ neighbors (enc v) := by
        rw [← hKH] at hv
        obtain ⟨a, _, rfl⟩ := mem_image.mp hv
        simpa only [BalancedCriticalSpectrum.flip_flip] using enc_flip (flip y a) a
      exact ⟨hyD, mem_inter.mpr ⟨hnear (by simp [H]), hnear (by simp [H])⟩⟩
    -- Add the excluded centre q to the encoded bank before counting the common neighbours.
    have hqB : enc q ∈ B := mem_inter.mpr
      ⟨by simpa only [BalancedCriticalSpectrum.flip_flip] using enc_flip (flip q j) j,
       by simpa only [BalancedCriticalSpectrum.flip_flip] using enc_flip (flip q k) k⟩
    have hqV : enc q ∉ V.map enc.toEmbedding := by
      intro hq
      obtain ⟨y, hy, he⟩ := mem_map.mp hq
      have h : y = q := enc.injective he
      have hqD := (hV y hy).1
      rw [h] at hqD
      exact hsep _ hxC _ hqD (flip_adj x i)
    have hsub : insert (enc q) (V.map enc.toEmbedding) ⊆ B := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hqB
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hu
        exact (hV y hy).2
    have hbound := (card_le_card hsub).trans (common_neighbors_card_le_two (enc.injective.ne hne))
    rw [card_insert_of_notMem hqV, card_map] at hbound
    change V.card ≤ 1
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SingletonFourteenEdge
