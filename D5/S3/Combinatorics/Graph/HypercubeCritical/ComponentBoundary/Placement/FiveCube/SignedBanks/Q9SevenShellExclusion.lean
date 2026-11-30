import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellReadout
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenPureComplement
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPureSevenCircuit

/-! The seven-point Huang orbit supplies a rank-one shell at any mixed bank. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenShellExclusion

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9ChosenBankTransport (chosenSupport mem_chosenSupport_iff lift transverse)
open Q9EightCircuitComplement (orbitBanks bankAction)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ModThreeRowCovariance (RowSupported rowSupported_chosenSupport rowSupported_map_iff)
open Q9SevenPureComplement (opposingBanks normalized_classification)
open Q9ThirteenPureSevenCircuit (pure_word_le_seven)
open Q9TransverseEigenSupport (support)
open Q9SevenShellCapacity (anchorWord inSeven)
open Q9SevenShellReadout (normalized_seven_capacity)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9TransverseSelfDual (code mem_code)
open HuangBalancedSymmetry (cube_action_regular_balanced)

set_option linter.style.longLine false
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private bankAction_apply bankAction_bne chosenSupport_normalize from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleAnchorNormalization
open private axisAction axisAction_free axisAction_transverse star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private axesAt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private normalize_flip normalize_center from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private parity_normalize_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private map_bankAction orbitBanks_nonempty orbitBanks_rowSupported bankAction_flip map_star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
open private contains_representative from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
open private star_word from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPureSevenCircuit
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private cycle_word from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleExclusion
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private def otherEven (a : Fin 7) : Fin 4 → Fin 8 :=
  ![![2, 3, 4, 5], ![1, 2, 3, 4], ![1, 2, 3, 4], ![1, 2, 6, 7],
    ![1, 3, 6, 7], ![1, 4, 6, 7], ![1, 5, 6, 7]] a

private def evenData (a : Fin 7) (v : Fin 4 → 𝔽₃) (i : Fin 8) : 𝔽₃ :=
  if i = otherEven a 0 then v 0 else if i = otherEven a 1 then v 1 else
  if i = otherEven a 2 then v 2 else if i = otherEven a 3 then v 3 else 0

private theorem evenCoverage : ∀ (a : Fin 7) (i : Fin 8),
    inSeven a (evenMask i).val = true →
      i = 0 ∨ i = otherEven a 0 ∨ i = otherEven a 1 ∨
        i = otherEven a 2 ∨ i = otherEven a 3 := by
  decide +kernel

private def zeroTest (a : Fin 7) (v : Fin 4 → 𝔽₃) : Bool :=
  (List.finRange 16).all fun p =>
    inSeven a p.val || decide (completeField (evenData a v) p = 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Check the four free coefficients at each anchor.
private theorem zeroData : ∀ (a : Fin 7) (v : Fin 4 → 𝔽₃), zeroTest a v = true →
    (List.finRange 16).all (fun p => decide (completeField (evenData a v) p = 0)) = true := by
  decide +kernel

open Classical in
private theorem seven_rank_one {C : Finset (Q 9)} (a : Fin 7)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hS : ∀ p : Mask, cubeMask p ∈ chosenSupport C false ↔ inSeven a p.val = true) :
    finrank 𝔽₃ (shorten code (chosenSupport C false)) = 1 := by
  let W := shorten code (chosenSupport C false)
  let ev : W →ₗ[𝔽₃] 𝔽₃ := (LinearMap.proj (cubeMask 0)).comp W.subtype
  have hinj : Function.Injective ev := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf0 : (f : Q 4 → 𝔽₃) (cubeMask 0) = 0 := LinearMap.mem_ker.mp hf
    obtain ⟨hc, hz⟩ := mem_shorten.mp f.property
    let v (i : Fin 4) := (f : Q 4 → 𝔽₃) (cubeMask (evenMask (otherEven a i)))
    have hdata : (fun i => (f : Q 4 → 𝔽₃) (cubeMask (evenMask i))) = evenData a v := by
      funext i
      unfold evenData
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      rename_i h0 h1 h2 h3
      by_cases hi : i = 0
      · subst i
        exact hf0
      exact hz _ (fun hp => (evenCoverage a i ((hS _).mp hp)).elim hi
        (fun h => h.elim h0 (fun h => h.elim h1 (fun h => h.elim h2 h3))) )
    have hcomplete (p : Mask) : completeField (evenData a v) p = (f : Q 4 → 𝔽₃) (cubeMask p) := by
      rw [← hdata]
      exact completeField_of_fixed f ((mem_code _).mp hc) p
    have htest : zeroTest a v = true := by
      apply List.all_eq_true.mpr
      intro p _
      cases hp : inSeven a p.val
      · simp [hcomplete, hz _ (by simpa [hp] using (hS p))]
      · simp
    have hall := List.all_eq_true.mp (zeroData a v htest)
    apply Subtype.ext
    funext q
    obtain ⟨p, rfl⟩ := cubeMask.surjective q
    exact (hcomplete p).symm.trans (of_decide_eq_true (hall p (by simp)))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_self] at hle
  have h0 : ∀ a : Fin 7, inSeven a 0 = true := by decide +kernel
  obtain ⟨f, hf, hz, he⟩ := Q9ModThreeTransverseCompression.exists_mod_three_transverse_eigenvector
    hr hb _ ((hS 0).mpr (h0 a))
  have hW : W ≠ ⊥ := by
    intro h
    have hm : f ∈ W := mem_shorten.mpr ⟨(mem_code f).mpr he, hz⟩
    rw [h, Submodule.mem_bot] at hm
    exact hf (congrFun hm _)
  exact le_antisymm hle (Submodule.one_le_finrank_iff.mpr hW)

private def translateTo (o : Q 4) : Q 4 ≃ Q 4 where
  toFun p i := p i != o i
  invFun p i := p i != o i
  left_inv p := by
    funext i
    change ((p i != o i) != o i) = p i
    cases p i <;> cases o i <;> rfl
  right_inv p := by
    funext i
    change ((p i != o i) != o i) = p i
    cases p i <;> cases o i <;> rfl

private theorem anchor_mem : ∀ p : Mask,
    cubeMask p ∈ orbitBanks 2 0 →
      ∃ a : Fin 7, p.val = anchorWord a := by
  decide +kernel

open Classical in
private theorem minimal_pure_line_orbit {S : Finset (Q 4)} {f : Q 4 → 𝔽₃}
    (hf : f ∈ code) (h0 : f ≠ 0) (hS : Q9TransverseEigenSupport.support f ⊆ S)
    (hmin : ∀ g : Q 4 → 𝔽₃, g ∈ code → g ≠ 0 →
      Q9TransverseEigenSupport.support g ⊆ S →
        (support f).card ≤ (support g).card) :
    ∃ (k : Fin 7) (a : Fin 384), support f = orbitBanks k a := by
  obtain ⟨k, a, hshape⟩ := contains_representative f h0 ((mem_code f).mp hf)
  have hsub : orbitBanks k a ⊆ Q9TransverseEigenSupport.support f := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hp
    exact mem_support.mpr (hshape v hv)
  obtain ⟨p, hp⟩ := orbitBanks_nonempty k a
  obtain ⟨g, hg, hz, he⟩ := (Q9TransverseEigenSupport.rowSupported_iff_eigen _).mp
    (orbitBanks_rowSupported k a) p hp
  have hg0 : g ≠ 0 := fun h => hg (congrFun h p)
  have hgsub : Q9TransverseEigenSupport.support g ⊆ orbitBanks k a := by
    intro q hq
    by_contra h
    exact mem_support.mp hq (hz q h)
  have hc₁ := hmin g ((mem_code g).mpr he) hg0 (hgsub.trans (hsub.trans hS))
  have hc₂ := card_le_card hgsub
  have hc₃ := card_le_card hsub
  have heq : Q9TransverseEigenSupport.support f = orbitBanks k a :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨k, a, heq⟩

private theorem orbit_base_image (k : Fin 7) (a : Fin 384) :
    (orbitBanks k 0).map (bankAction a).toEmbedding = orbitBanks k a := by
  have h0 : ∀ i : Fin 7, orbitBanks i 0 =
      (Q9TransverseEigenOrbits.representative i).map cubeMask.toEmbedding := by
    decide +kernel
  rw [h0 k, map_bankAction, orbitBanks]

private theorem orbit_base (k : Fin 7) (a : Fin 384) :
    (orbitBanks k a).map (bankAction a).symm.toEmbedding = orbitBanks k 0 := by
  rw [← orbit_base_image k a]
  ext p
  simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]

private theorem translated_orbit (k : Fin 7) (a : Fin 384) (t : Mask) :
    ∃ j : Fin 384, ((orbitBanks k 0).map (translateTo (cubeMask t)).toEmbedding).map
      (bankAction a).toEmbedding = orbitBanks k j := by
  let T := translateTo (cubeMask t)
  let A := bankAction a
  let z := cubeMask.symm (A (cubeMask t))
  let j : Fin 384 := ⟨16 * (a.val / 16) + z.val, by
    have ha := a.isLt
    have hz := z.isLt
    omega⟩
  have haxes : axesAt j = axesAt a := by
    have hj : j.val / 16 = a.val / 16 := by
      have hz := z.isLt
      change (16 * (a.val / 16) + z.val) / 16 = a.val / 16
      omega
    simp only [axesAt, hj]
  have hz : Fin.ofNat 16 j.val = z := by
    apply Fin.ext
    have h := z.isLt
    change (16 * (a.val / 16) + z.val) % 16 = z.val
    omega
  have heq : T.trans A = bankAction j := by
    ext p i
    rw [Equiv.trans_apply, bankAction_apply j p i, haxes, hz, Equiv.apply_symm_apply]
    change A (T p) i = (p ((axesAt a).symm i) != A (cubeMask t) i)
    have hb := bankAction_bne a (T p) (cubeMask t) i
    change (A (T p) i != A (cubeMask t) i) =
      ((p ((axesAt a).symm i) != cubeMask t ((axesAt a).symm i)) !=
        cubeMask t ((axesAt a).symm i)) at hb
    have cancel : ∀ x y : Bool, ((x != y) != y) = x := by decide
    rw [cancel] at hb
    rw [← hb, cancel]
  refine ⟨j, ?_⟩
  rw [map_map, ← show (T.trans A).toEmbedding = T.toEmbedding.trans A.toEmbedding from rfl,
    heq, orbit_base_image]

private theorem seven_translate : ∀ (a : Fin 7) (p : Mask),
    cubeMask p ∈ (orbitBanks 2 0).map
      (translateTo (cubeMask (Fin.ofNat 16 (anchorWord a)))).toEmbedding ↔
        inSeven a p.val = true := by
  decide +kernel

open Classical in
private theorem mixed_origin_capacity {C D : Finset (Q 9)} {b : Bool} {n : Nat}
    (p : Q 4) (π : Equiv.Perm (Fin 4)) (e : Q 4 ≃ Q 4)
    (he : ∀ q i, e q i = (q (π i) != p (π i)))
    (hp : p ∈ chosenSupport D b)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D b 2)
    (bound : ∀ (C' D' : Finset (Q 9)),
      ((hypercube 9).induce (C' : Set (Q 9))).IsRegularOfDegree 3 → IsBalanced C' →
      chosenSupport C' false = (chosenSupport C b).map e.toEmbedding →
      chosenSupport D' false = (chosenSupport D b).map e.toEmbedding →
      lift (fun _ => false) (cubeBitVec 4 0) ∈ bank D' transverse false (cubeBitVec 4 0) →
      (∀ x ∈ C', ∀ y ∈ D', 2 ≤ hammingDist x y) →
      (∀ T ∈ minimumDisplacements C' D' false 2, ¬ T ⊆ univ.map free) →
      (∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements C' D' false 2) →
      (C'.filter fun x => parity x = false).card + (D'.filter fun x => parity x = false).card ≤ n) :
    (C.filter fun x => parity x = b).card + (D.filter fun x => parity x = b).card ≤ n := by
  obtain ⟨u, hu, hpar⟩ := mem_chosenSupport_iff.mp hp
  let o := lift u p
  let σ := axisAction π
  let g := normalize σ o
  let C' := C.map g.toEmbedding
  let D' := D.map g.toEmbedding
  have he' (q : Q 4) (i : Fin 4) : e q i = (q (π i) != o (transverse (π i))) := by
    rw [he, show o (transverse (π i)) = p (π i) from congrFun (lift_transverse _ _) _]
  have hshift : b + parity o = false := by
    change b + parity (lift u p) = false
    rw [hpar]
    cases b <;> rfl
  have hflip (x : Q 9) (i : Fin 9) : g (flip x i) = flip (g x) (σ.symm i) := by
    simpa [g] using normalize_flip σ.symm o x i
  have hC' := cube_action_regular_balanced g σ.symm hflip hr hb
  have hcImage : C' = C.image g := map_eq_image g.toEmbedding C
  have hRC : ((hypercube 9).induce (C' : Set (Q 9))).IsRegularOfDegree 3 :=
    hcImage.symm ▸ hC'.1
  have hBC : IsBalanced C' := hcImage.symm ▸ hC'.2
  have hsep' (x : Q 9) (hx : x ∈ C') (y : Q 9) (hy : y ∈ D') :
      2 ≤ hammingDist x y := by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    change 2 ≤ hammingDist (normalize σ o v) (normalize σ o w)
    rw [normalize_hammingDist]
    exact hsep v hv w hw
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
    obtain ⟨j, _, hb⟩ := mem_map.mp (hsub (mem_map_of_mem σ.symm.toEmbedding hi))
    have hji : (j.castAdd 4 : Fin 9) = i := by
      calc
        _ = σ (j.castAdd 4) := (axisAction_free π j).symm
        _ = i := by
          change (j.castAdd 4 : Fin 9) = σ.symm i at hb
          simpa only [Equiv.apply_symm_apply] using congrArg σ hb
    exact mem_map.mpr ⟨j, mem_univ _, hji⟩
  have haxis' (i : Fin 4) : ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C' D' false 2 := by
    rw [hfam]
    intro hT
    obtain ⟨U, hU, heq⟩ := mem_map.mp hT
    have hU' : U = ({0, transverse (π i)} : Finset (Fin 9)) := by
      have h := congrArg (fun V : Finset (Fin 9) => V.map σ.toEmbedding) heq
      simpa [map_map, show σ (transverse i) = transverse (π i) from axisAction_transverse π i,
        show σ 0 = 0 from axisAction_free π 0] using h
    exact haxis (π i) (hU' ▸ hU)
  have hsupport (T : Finset (Q 9)) :
      chosenSupport (T.map g.toEmbedding) false = (chosenSupport T b).map e.toEmbedding := by
    rw [← hshift]
    exact chosenSupport_normalize π o e he' T b
  have horigin : origin ∈ D' := normalize_center σ o ▸ mem_map_of_mem g.toEmbedding hu
  have hstart : lift (fun _ => false) (cubeBitVec 4 0) ∈
      bank D' transverse false (cubeBitVec 4 0) := by
    exact mem_bank.mpr ⟨
      (show lift (fun _ => false) (cubeBitVec 4 (0 : BitVec 4)) = origin by decide +kernel).symm ▸
        horigin, by decide +kernel, lift_transverse _ _⟩
  have h := bound C' D' hRC hBC (hsupport C) (hsupport D) hstart hsep' hfree' haxis'
  have hcount (T : Finset (Q 9)) :
      ((T.map g.toEmbedding).filter fun x => parity x = false).card =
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

open Classical in
/-- A seven-bank chosen support in the cube orbit leaves room for at most
125 chosen vertices whenever a mixed bank supplies the origin of a free shell. -/
theorem seven_orbit_capacity {C D : Finset (Q 9)} {b : Bool} (g₀ : Fin 384)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D b 2)
    (hC : chosenSupport C b = orbitBanks 2 g₀)
    (hmixed : (chosenSupport C b ∩ chosenSupport D b).Nonempty) :
    (C.filter fun x => parity x = b).card + (D.filter fun x => parity x = b).card ≤ 125 := by
  obtain ⟨p, hp⟩ := hmixed
  let π := axesAt g₀
  let A := bankAction g₀
  let e := A.symm.trans (translateTo (A.symm p))
  have he (q : Q 4) (i : Fin 4) : e q i = (q (π i) != p (π i)) := by
    change (A.symm q i != A.symm p i) = _
    have h := bankAction_bne g₀ (A.symm q) (A.symm p) (π i)
    change (A (A.symm q) (π i) != A (A.symm p) (π i)) =
      (A.symm q (π.symm (π i)) != A.symm p (π.symm (π i))) at h
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h.symm
  have hp' : A.symm p ∈ orbitBanks 2 0 := by
    rw [← orbit_base 2 g₀]
    exact mem_map_of_mem A.symm.toEmbedding (hC ▸ (mem_inter.mp hp).1)
  let w := cubeMask.symm (A.symm p)
  have hw : cubeMask w = A.symm p := cubeMask.apply_symm_apply _
  obtain ⟨a, ha⟩ := anchor_mem w (hw.symm ▸ hp')
  have ha' : w = Fin.ofNat 16 (anchorWord a) := by
    apply Fin.ext
    simp [← ha]
  apply mixed_origin_capacity p π e he (mem_inter.mp hp).2 hr hb hsep hfree haxis
  intro C' D' hRC hBC hSC _ hstart hsep' hfree' haxis'
  have hnorm : ∀ q : Mask, cubeMask q ∈ chosenSupport C' false ↔ inSeven a q.val = true := by
    rw [hSC, hC, show e.toEmbedding = A.symm.toEmbedding.trans
      (translateTo (A.symm p)).toEmbedding from rfl, ← map_map, orbit_base 2 g₀, ← hw, ha']
    exact fun q => seven_translate a q
  exact normalized_seven_capacity a hRC hBC (seven_rank_one a hRC hBC hnorm)
    (fun q => by rw [cycle_word]; exact hnorm q) hstart hsep' hfree' haxis'

open Classical in
private theorem pure_orbit_normalize {R B : Finset (Q 9)} {b : Bool} (k : Fin 7) (a : Fin 384)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hS : orbitBanks k a ⊆ chosenSupport R b \ chosenSupport B b)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hstarsR : ∀ p, ¬ (star p : Finset (Q 4)) ⊆ chosenSupport R b \ chosenSupport B b)
    (hstarsB : ∀ p, ¬ (star p : Finset (Q 4)) ⊆ chosenSupport B b \ chosenSupport R b) :
    let A := bankAction a
    let R₀ := (chosenSupport R b).map A.symm.toEmbedding
    let B₀ := (chosenSupport B b).map A.symm.toEmbedding
    RowSupported R₀ ∧ RowSupported B₀ ∧ orbitBanks k 0 ⊆ R₀ \ B₀ ∧
      (R₀ \ B₀).card + (B₀ \ R₀).card = 13 ∧
        (∀ p, ¬ (star p : Finset (Q 4)) ⊆ R₀ \ B₀) ∧ ∀ p, ¬ (star p : Finset (Q 4)) ⊆ B₀ \ R₀ := by
  dsimp only
  let A := bankAction a
  let R₀ := (chosenSupport R b).map A.symm.toEmbedding
  let B₀ := (chosenSupport B b).map A.symm.toEmbedding
  have restore (S : Finset (Q 4)) : (S.map A.symm.toEmbedding).map A.toEmbedding = S := by
    simp [map_map]
  have transport (S : Finset (Q 4)) (hs : RowSupported S) :
      RowSupported (S.map A.symm.toEmbedding) :=
    (rowSupported_map_iff A (axesAt a) (bankAction_flip a) (S.map A.symm.toEmbedding)).mp
      (by rw [restore]; exact hs)
  have hswap (X Y : Finset (Q 4)) :
      (X \ Y).map A.symm.toEmbedding = X.map A.symm.toEmbedding \ Y.map A.symm.toEmbedding :=
    map_sdiff (f := A.symm.toEmbedding) X Y
  have shift_stars (X Y : Finset (Q 4)) (h : ∀ p, ¬ (star p : Finset (Q 4)) ⊆ X \ Y) :
      ∀ p, ¬ (star p : Finset (Q 4)) ⊆ X.map A.symm.toEmbedding \ Y.map A.symm.toEmbedding := by
    intro p hp
    rw [← hswap] at hp
    have hm := (map_subset_map (f := A.toEmbedding)).mpr hp
    rw [map_star a p, restore] at hm
    exact h _ hm
  have hs : orbitBanks k 0 ⊆ R₀ \ B₀ := by
    have hm := (map_subset_map (f := A.symm.toEmbedding)).mpr hS
    rw [orbit_base k, hswap] at hm
    exact hm
  have hc : (R₀ \ B₀).card + (B₀ \ R₀).card = 13 := by
    rw [← hswap, ← hswap, card_map, card_map]
    exact hpure
  exact ⟨transport _ (rowSupported_chosenSupport hr hR),
    transport _ (rowSupported_chosenSupport hb hB), hs, hc, shift_stars _ _ hstarsR,
    shift_stars _ _ hstarsB⟩

open Classical in
private theorem exclusion_of_normalized_complement {R B : Finset (Q 9)} {b : Bool}
    (a : Fin 384)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hB : IsBalanced B)
    (hconn : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements B R b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements B R b 2)
    (hshape : (∃ p, (chosenSupport B b).map (bankAction a).symm.toEmbedding = star p) ∨
      (∃ t : Mask, (chosenSupport B b).map (bankAction a).symm.toEmbedding =
        (orbitBanks 2 0).map (translateTo (cubeMask t)).toEmbedding) ∧
      (((chosenSupport R b).map (bankAction a).symm.toEmbedding) ∩
        ((chosenSupport B b).map (bankAction a).symm.toEmbedding)).Nonempty) :
    (B.filter fun x => parity x = b).card + (R.filter fun x => parity x = b).card ≤ 125 := by
  let A := bankAction a
  have restore (S : Finset (Q 4)) : (S.map A.symm.toEmbedding).map A.toEmbedding = S := by
    simp [map_map]
  rcases hshape with ⟨p, hp⟩ | ⟨⟨t, ht⟩, hm⟩
  · have hstar : chosenSupport B b = star (A p) := by
      rw [← restore (chosenSupport B b), hp, map_star a p]
    exact (Q9PureStarExclusion.no_chosen_star hb hB hconn hstar).elim
  · obtain ⟨j, hj⟩ := translated_orbit 2 a t
    have hBshape : chosenSupport B b = orbitBanks 2 j := by
      rw [← restore (chosenSupport B b), ht]
      exact hj
    have hmix : (chosenSupport B b ∩ chosenSupport R b).Nonempty := by
      rw [← map_inter] at hm
      obtain ⟨x, hx⟩ := hm
      obtain ⟨y, hy, _⟩ := mem_map.mp hx
      exact ⟨y, by simpa [inter_comm] using hy⟩
    exact seven_orbit_capacity j hb hB hsep hfree haxis hBshape hmix

open Classical in
private theorem seven_case_capacity {R B : Finset (Q 9)} {b : Bool} {f : Q 4 → 𝔽₃}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hconn : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements B R b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements B R b 2)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hf : f ∈ code) (hf0 : f ≠ 0)
    (hfsub : support f ⊆ chosenSupport R b \ chosenSupport B b) (hfsize : (support f).card = 7)
    (hmin : ∀ g : Q 4 → 𝔽₃, g ∈ code → g ≠ 0 →
      (support g ⊆ chosenSupport R b \ chosenSupport B b ∨
        support g ⊆ chosenSupport B b \ chosenSupport R b) → 7 ≤ (support g).card) :
    (B.filter fun x => parity x = b).card + (R.filter fun x => parity x = b).card ≤ 125 := by
  obtain ⟨k, a, ha⟩ := minimal_pure_line_orbit hf hf0 hfsub
    (fun g hg hg0 hs => hfsize ▸ hmin g hg hg0 (Or.inl hs))
  have hc : (Q9TransverseEigenOrbits.representative k).card = 7 := by
    simpa only [ha, orbitBanks, card_map] using hfsize
  have hk : ∀ j : Fin 7, (Q9TransverseEigenOrbits.representative j).card = 7 → j = 2 := by
    decide +kernel
  have htype := hk k hc
  subst k
  have hstars (p : Q 4) (h :
      star p ⊆ chosenSupport R b \ chosenSupport B b ∨
        star p ⊆ chosenSupport B b \ chosenSupport R b) : False := by
    obtain ⟨hg, hg0, hsub, hsize⟩ := star_word p
    have hmin' := hmin _ hg hg0 (h.imp (fun h => hsub.trans h) (fun h => hsub.trans h))
    omega
  obtain ⟨hrs, hbs, hs, hc, haR, haB⟩ := pure_orbit_normalize 2 a hr hb hR hB
    (ha ▸ hfsub) hpure
    (fun p h => hstars p (Or.inl h)) (fun p h => hstars p (Or.inr h))
  have hshape := normalized_classification hrs hbs hBn.map hs hc haR haB
  have htrans (k : Fin 2) :
      opposingBanks k = (orbitBanks 2 0).map
        (translateTo (cubeMask (if k = 0 then 13 else 14))).toEmbedding := by
    revert k
    decide +kernel
  apply exclusion_of_normalized_complement a hb hB hconn hsep hfree haxis
  rcases hshape with ⟨hB0 | hB1, hm⟩ | hB0 | hB1
  · exact Or.inr ⟨⟨13, hB0.trans (htrans 0)⟩, hm⟩
  · exact Or.inr ⟨⟨14, hB1.trans (htrans 1)⟩, hm⟩
  · exact Or.inl ⟨cubeMask 12, hB0⟩
  · exact Or.inl ⟨cubeMask 15, hB1⟩

open Classical in
/-- A thirteen-pure candidate of the required size has a pure codeword on
at most six banks. The seven-bank case leaves fewer than 129 chosen vertices. -/
theorem pure_word_le_six {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hcR : ((hypercube 9).induce (R : Set (Q 9))).Connected)
    (hcB : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hRn : (chosenSupport R b).Nonempty) (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements R B b 2)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    ∃ f : Q 4 → 𝔽₃, f ∈ code ∧ f ≠ 0 ∧ (support f).card ≤ 6 ∧
      (support f ⊆ chosenSupport R b \ chosenSupport B b ∨
       support f ⊆ chosenSupport B b \ chosenSupport R b) := by
  by_contra hn
  have hmin (f : Q 4 → 𝔽₃) (hf : f ∈ code) (hf0 : f ≠ 0)
      (hs : support f ⊆ chosenSupport R b \ chosenSupport B b ∨
        support f ⊆ chosenSupport B b \ chosenSupport R b) : 7 ≤ (support f).card := by
    by_contra h
    exact hn ⟨f, hf, hf0, by omega, hs⟩
  obtain ⟨f, hf, hf0, hfsize, hs⟩ :=
    pure_word_le_seven hr hb hR hB hcR hcB hRn hBn hsep hfree haxis hpure hbig
  have h7 : (support f).card = 7 := le_antisymm hfsize (hmin f hf hf0 hs)
  rcases hs with hs | hs
  · have hsep' (x : Q 9) (hx : x ∈ B) (y : Q 9) (hy : y ∈ R) : 2 ≤ hammingDist x y := by
      rw [hammingDist_comm]
      exact hsep y hy x hx
    have hswap := minimumDisplacements_swap_two R B b
    have hcap := seven_case_capacity hr hb hR hB hcB hBn hsep' (hswap ▸ hfree)
      (hswap ▸ haxis) hpure hf hf0 hs h7 hmin
    omega
  · have hcap := seven_case_capacity hb hr hB hR hcR hRn hsep hfree haxis
      (by omega) hf hf0 hs h7 (fun g hg hg0 hs' => hmin g hg hg0 (hs'.symm))
    omega

#print axioms pure_word_le_six
#print axioms seven_orbit_capacity

end Q9SevenShellExclusion
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
