import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleAnchorNormalization
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleEncodedReadout
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangBalancedSymmetry

/-! The complementary cycle is excluded at every transverse cube image. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CycleExclusion

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open Q9ChosenBankTransport (chosenSupport mem_chosenSupport_iff lift transverse)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9TransverseSelfDual (code mem_code)
open Q9IsotropicHuang (parity flipSign)
open Q9ModThreeRowCovariance (huangRow)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9CycleAnchorNormalization (cycleBanks exists_cycle_anchor_normalization)
open Q9CycleShellCapacity (Anchor inCycle mixed)
open Q9CycleContactCapacity (vertex vertex_apply)
open Q9CycleEncodedReadout (normalized_cycle_capacity)
open Q9EightCircuitComplement (bankAction)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open Q9ThreeMixedSplitParity (no_three_mixed_split)
open HuangBalancedSymmetry (cube_action_regular_balanced)
open private normalize_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private parity_normalize_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

local notation "𝔽₃" => ZMod 3

private theorem cycle_mask : ∀ p : Fin 16,
    cubeMask p ∈ cycleBanks ↔ inCycle p.val = true := by
  decide +kernel

private theorem cycle_word : ∀ p : Fin 16, cubeBitVec 4 (BitVec.ofFin p) = cubeMask p := by
  decide +kernel

private theorem row_expansion (f : Q 4 → 𝔽₃) (hf : f ∈ code) (p : Mask) :
    (flipSign 0 (cubeMask p) : 𝔽₃) * f (cubeMask (maskFlip p 0)) +
      (flipSign 1 (cubeMask p) : 𝔽₃) * f (cubeMask (maskFlip p 1)) +
      (flipSign 2 (cubeMask p) : 𝔽₃) * f (cubeMask (maskFlip p 2)) +
      (flipSign 3 (cubeMask p) : 𝔽₃) * f (cubeMask (maskFlip p 3)) = f (cubeMask p) := by
  simpa only [huangRow, ← decode_flip, Fin.sum_univ_four] using (mem_code f).mp hf (cubeMask p)

private theorem zero_at_anchor {f : Q 4 → 𝔽₃} (h : f ∈ shorten code cycleBanks)
    (h0 : f (cubeMask 0) = 0) : f = 0 := by
  obtain ⟨hf, hz⟩ := mem_shorten.mp h
  have z (p : Mask) (hp : inCycle p.val = false) : f (cubeMask p) = 0 :=
    hz (cubeMask p) (fun h => by simpa [hp] using (cycle_mask p).mp h)
  have h4 := row_expansion f hf 4
  have h7 := row_expansion f hf 7
  have h8 := row_expansion f hf 8
  change (1 : 𝔽₃) * f (cubeMask 5) + (-1) * f (cubeMask 6) +
      1 * f (cubeMask 0) + 1 * f (cubeMask 12) = f (cubeMask 4) at h4
  change (1 : 𝔽₃) * f (cubeMask 6) + 1 * f (cubeMask 5) +
      1 * f (cubeMask 3) + 1 * f (cubeMask 15) = f (cubeMask 7) at h7
  change (1 : 𝔽₃) * f (cubeMask 9) + (-1) * f (cubeMask 10) +
      1 * f (cubeMask 12) + (-1) * f (cubeMask 0) = f (cubeMask 8) at h8
  have h5 : f (cubeMask 5) = 0 := by
    simpa [z 6 (by decide), z 12 (by decide), z 4 (by decide), h0] using h4
  have h10 : f (cubeMask 10) = 0 := by
    simpa [z 9 (by decide), z 12 (by decide), z 8 (by decide), h0] using h8
  have h15 : f (cubeMask 15) = 0 := by
    simpa [z 6 (by decide), z 3 (by decide), z 7 (by decide), h5] using h7
  have hEven : (fun i => f (cubeMask (evenMask i))) = 0 := by
    funext i
    fin_cases i <;> first | exact h0 | exact h5 | exact h10 | exact h15 | exact z _ (by decide)
  funext q
  obtain ⟨p, rfl⟩ := cubeMask.surjective q
  rw [← completeField_of_fixed f ((mem_code f).mp hf) p, hEven]
  have hz' : ∀ p, completeField (0 : Fin 8 → 𝔽₃) p = 0 := by decide +kernel
  exact hz' p

open Classical in
private theorem cycle_rank_one {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (hS : chosenSupport C false = cycleBanks) : finrank 𝔽₃ (shorten code cycleBanks) = 1 := by
  let W := shorten code cycleBanks
  let ev : W →ₗ[𝔽₃] 𝔽₃ := (LinearMap.proj (cubeMask 0)).comp W.subtype
  have hinj : Function.Injective ev := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    exact Subtype.ext (zero_at_anchor f.property (LinearMap.mem_ker.mp hf))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_self] at hle
  have h0 : cubeMask 0 ∈ chosenSupport C false := hS.symm ▸ (cycle_mask 0).mpr (by decide)
  obtain ⟨f, hf, hz, hfix⟩ :=
    Q9ModThreeTransverseCompression.exists_mod_three_transverse_eigenvector hr hb _ h0
  rw [hS] at hz
  have hW : W ≠ ⊥ := by
    intro h
    have hm : f ∈ W := mem_shorten.mpr ⟨(mem_code f).mpr hfix, hz⟩
    rw [h, Submodule.mem_bot] at hm
    exact hf (congrFun hm _)
  exact le_antisymm hle (Submodule.one_le_finrank_iff.mpr hW)

private theorem cycle_even_bank : ∀ p : Fin 16, inCycle p.val = true →
    cubeParity (cubeMask p) = false → p = 0 ∨ p = 5 ∨ p = 10 ∨ p = 15 := by
  decide +kernel

open Classical in
private theorem mixed_anchor {C D : Finset (Q 9)}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (hC : chosenSupport C false = cycleBanks)
    (hcover : chosenSupport C false ∪ chosenSupport D false = univ)
    (hthree : (chosenSupport C false ∩ chosenSupport D false).card = 3)
    (h0 : cubeMask 0 ∈ chosenSupport D false) :
    ∃ anchor : Anchor, ∀ (p : Fin 16), inCycle p.val = true →
      cubeMask p ∈ chosenSupport D false → mixed anchor p.val = true := by
  let M := chosenSupport C false ∩ chosenSupport D false
  have hz : cubeMask 0 ∈ M := mem_inter.mpr ⟨hC.symm ▸ (cycle_mask 0).mpr (by decide), h0⟩
  have hsize : (M.erase (cubeMask 0)).card = 2 := by
    rw [card_erase_of_mem hz]
    exact congrArg (fun n : ℕ => n - 1) hthree
  obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.mp hsize
  have hx : x ≠ cubeMask 0 := (mem_erase.mp (hpair.symm ▸ mem_insert_self _ _)).1
  have hy : y ≠ cubeMask 0 := (mem_erase.mp (hpair.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hM : chosenSupport C false ∩ chosenSupport D false = {cubeMask 0, x, y} := by
    change M = _
    rw [← insert_erase hz, hpair]
  have hzero : cubeParity (cubeMask 0) = false := by decide +kernel
  have hxpar : cubeParity x = false := by
    by_contra hxne
    by_cases hypar : cubeParity y = false
    · exact no_three_mixed_split hrC hrD hbC hbD hsep hfree hcover
        (hM.trans (congrArg (insert (cubeMask 0)) (pair_comm x y))) hy.symm hx.symm hxy.symm
        (hzero.trans hypar.symm) (fun h => hxne (h.symm.trans hzero))
    · have htrue : cubeParity x = cubeParity y := by
        exact (Bool.eq_true_of_not_eq_false hxne).trans (Bool.eq_true_of_not_eq_false hypar).symm
      have heq : chosenSupport C false ∩ chosenSupport D false = {x, y, cubeMask 0} := by
        simpa only [insert_comm (cubeMask 0) x, pair_comm (cubeMask 0) y] using hM
      exact no_three_mixed_split hrC hrD hbC hbD hsep hfree hcover heq
        hxy hx hy htrue (fun h => hxne (h.trans hzero))
  have hypar : cubeParity y = false := by
    by_contra hyne
    exact no_three_mixed_split hrC hrD hbC hbD hsep hfree hcover hM
      hx.symm hy.symm hxy (hzero.trans hxpar.symm) (fun h => hyne (h.symm.trans hzero))
  obtain ⟨q, rfl⟩ := cubeMask.surjective x
  obtain ⟨r, rfl⟩ := cubeMask.surjective y
  have hq : q = 5 ∨ q = 10 ∨ q = 15 := by
    have hm : cubeMask q ∈ M := by
      change cubeMask q ∈ chosenSupport C false ∩ chosenSupport D false
      rw [hM]
      exact mem_insert_of_mem (mem_insert_self _ _)
    have hcycle : cubeMask q ∈ cycleBanks := hC ▸ (mem_inter.mp hm).1
    exact (cycle_even_bank q ((cycle_mask q).mp hcycle) hxpar).resolve_left
      (fun he => hx (congrArg cubeMask he))
  have hr : r = 5 ∨ r = 10 ∨ r = 15 := by
    have hm : cubeMask r ∈ M := by
      change cubeMask r ∈ chosenSupport C false ∩ chosenSupport D false
      rw [hM]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hcycle : cubeMask r ∈ cycleBanks := hC ▸ (mem_inter.mp hm).1
    exact (cycle_even_bank r ((cycle_mask r).mp hcycle) hypar).resolve_left
      (fun he => hy (congrArg cubeMask he))
  have hh : ∃ anchor : Anchor, ∀ p : Fin 16, p = 0 ∨ p = q ∨ p = r →
      mixed anchor p.val = true := by
    rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact ⟨.omit5, by decide +kernel⟩ |
        exact ⟨.omit10, by decide +kernel⟩ | exact ⟨.omit15, by decide +kernel⟩
  obtain ⟨anchor, ha⟩ := hh
  refine ⟨anchor, fun p hp hD => ha p ?_⟩
  have hm : cubeMask p ∈ M := mem_inter.mpr ⟨hC.symm ▸ (cycle_mask p).mpr hp, hD⟩
  simpa only [M, hM, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq] using hm

set_option maxHeartbeats 800000 in
open Classical in
/-- A complementary cycle in any transverse orbit bounds the joint chosen size by 110. -/
theorem cycle_orbit_capacity {C D : Finset (Q 9)} {b : Bool} (a : Fin 384)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4,
      ({0, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hcycle : chosenSupport C b = cycleBanks.map (bankAction a).toEmbedding)
    (hcover : chosenSupport C b ∪ chosenSupport D b = univ)
    (hthree : (chosenSupport C b ∩ chosenSupport D b).card = 3) :
    (C.filter fun x => parity x = b).card + (D.filter fun x => parity x = b).card ≤ 110 := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (chosenSupport C b ∩ chosenSupport D b).card by omega)
  obtain ⟨u, hu, hpar⟩ := mem_chosenSupport_iff.mp (mem_inter.mp hp).2
  let o := lift u p
  have hproj : o ∘ transverse = p := lift_transverse _ _
  have hop : o ∘ transverse ∈ cycleBanks.map (bankAction a).toEmbedding := by
    rw [hproj, ← hcycle]
    exact (mem_inter.mp hp).1
  obtain ⟨σ, π, e, hσfree, hσtrans, hnorm, hmap, hsupp⟩ :=
    exists_cycle_anchor_normalization a hop
  let g := normalize σ o
  let C' := C.map g.toEmbedding
  let D' := D.map g.toEmbedding
  have hshift : b + parity o = false := by
    change b + parity (lift u p) = false
    rw [hpar]
    cases b <;> rfl
  have hflip (x : Q 9) (i : Fin 9) : g (flip x i) = flip (g x) (σ.symm i) := by
    simpa [g] using normalize_flip σ.symm o x i
  have hC' := cube_action_regular_balanced g σ.symm hflip hrC hbC
  have hD' := cube_action_regular_balanced g σ.symm hflip hrD hbD
  have hcImage : C' = C.image g := map_eq_image g.toEmbedding C
  have hdImage : D' = D.image g := map_eq_image g.toEmbedding D
  have hRC : ((hypercube 9).induce (C' : Set (Q 9))).IsRegularOfDegree 3 := by
    rw [hcImage]
    exact hC'.1
  have hRD : ((hypercube 9).induce (D' : Set (Q 9))).IsRegularOfDegree 3 := by
    rw [hdImage]
    exact hD'.1
  have hBC : IsBalanced C' := hcImage.symm ▸ hC'.2
  have hBD : IsBalanced D' := hdImage.symm ▸ hD'.2
  have hsep' (x : Q 9) (hx : x ∈ C') (y : Q 9) (hy : y ∈ D') :
      2 ≤ hammingDist x y := by
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    change 2 ≤ hammingDist (normalize σ o u) (normalize σ o v)
    rw [normalize_hammingDist]
    exact hsep u hu v hv
  have hfam : minimumDisplacements C' D' false 2 =
      (minimumDisplacements C D b 2).map (mapEmbedding σ.symm.toEmbedding).toEmbedding := by
    rw [← hshift]
    exact normalize_minimumDisplacements σ o C D b 2
  have hfree' : ∀ T ∈ minimumDisplacements C' D' false 2, ¬ T ⊆ univ.map free := by
    intro T hT hsub
    rw [hfam] at hT
    obtain ⟨U, hU, rfl⟩ := mem_map.mp hT
    apply hfree U hU
    intro i hi
    have h := hsub (mem_map_of_mem σ.symm.toEmbedding hi)
    obtain ⟨j, _, he⟩ := mem_map.mp h
    have he' : (j.castAdd 4 : Fin 9) = σ.symm i := he
    have : (j.castAdd 4 : Fin 9) = i := (hσfree j).symm.trans (by simpa only [Equiv.apply_symm_apply] using congrArg σ he')
    exact mem_map.mpr ⟨j, mem_univ _, this⟩
  have haxis' (i : Fin 4) : ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C' D' false 2 := by
    rw [hfam]
    intro hT
    obtain ⟨U, hU, he⟩ := mem_map.mp hT
    have hU' : U = ({0, transverse (π i)} : Finset (Fin 9)) := by
      have h := congrArg (fun V : Finset (Fin 9) => V.map σ.toEmbedding) he
      simpa [map_map, hσtrans, show σ 0 = 0 from hσfree 0] using h
    exact haxis (π i) (hU' ▸ hU)
  have hSC : chosenSupport C' false = (chosenSupport C b).map e.toEmbedding := by
    rw [← hshift]
    exact hsupp C b
  have hSD : chosenSupport D' false = (chosenSupport D b).map e.toEmbedding := by
    rw [← hshift]
    exact hsupp D b
  have hcycle' : chosenSupport C' false = cycleBanks := by rw [hSC, hcycle, hmap]
  have hcover' : chosenSupport C' false ∪ chosenSupport D' false = univ := by
    rw [hSC, hSD, ← map_union, hcover]
    simp
  have hthree' : (chosenSupport C' false ∩ chosenSupport D' false).card = 3 := by
    rw [hSC, hSD, ← map_inter, card_map, hthree]
  have horigin : origin ∈ D' := hnorm ▸ mem_map_of_mem g.toEmbedding hu
  have h0D : cubeMask 0 ∈ chosenSupport D' false := by
    apply mem_chosenSupport_iff.mpr
    refine ⟨fun _ => false, ?_, by decide +kernel⟩
    exact (show lift (fun _ => false) (cubeMask 0) = origin by decide +kernel).symm ▸ horigin
  obtain ⟨anchor, hanchor⟩ :=
    mixed_anchor hRC hRD hBC hBD hsep' hfree' hcycle' hcover' hthree' h0D
  have hstart : lift (fun _ => false) (cubeBitVec 4 0) ∈
      bank D' transverse false (cubeBitVec 4 0) := by
    exact mem_bank.mpr ⟨
      (show lift (fun _ => false) (cubeBitVec 4 0) = origin by decide +kernel).symm ▸ horigin,
      by decide +kernel, lift_transverse _ _⟩
  have hcycle_mask (p : Fin 16) :
      cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C' false ↔ inCycle p.val = true := by
    rw [cycle_word, hcycle']
    exact cycle_mask p
  have hmixed (p : Fin 16) (u : Fin 32) (hp : inCycle p.val = true)
      (hu : vertex (p, u) ∈ D') (hpar : parity (vertex (p, u)) = false) :
      mixed anchor p.val = true := by
    apply hanchor p hp
    rw [← cycle_word p]
    exact mem_chosenSupport_iff.mpr
      ⟨cubeBitVec 5 (BitVec.ofFin u), vertex_apply p u ▸ hu, vertex_apply p u ▸ hpar⟩
  have hline : finrank 𝔽₃ (shorten code (chosenSupport C' false)) = 1 := by
    rw [hcycle']
    exact cycle_rank_one hRC hBC hcycle'
  have h := normalized_cycle_capacity anchor hRC hBC hline hcycle_mask hstart
    hmixed hsep' hfree' haxis'
  have hcount (T : Finset (Q 9)) : ((T.map g.toEmbedding).filter fun x => parity x = false).card =
      (T.filter fun x => parity x = b).card := by
    have hf : (T.map g.toEmbedding).filter (fun x => parity x = false) =
        (T.filter fun x => parity x = b).map g.toEmbedding := by
      ext x
      obtain ⟨y, rfl⟩ := g.surjective x
      simp only [mem_filter, mem_map_equiv, g.symm_apply_apply]
      exact and_congr_right fun _ => hshift ▸ parity_normalize_eq σ o y b
    rw [hf, card_map]
  rw [hcount C, hcount D] at h
  exact h

#print axioms cycle_orbit_capacity

end Q9CycleExclusion
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
