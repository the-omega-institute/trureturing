import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPureComplement
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits

/-! Rank-one shortening and the three eight-bank transverse orbits. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9EightCircuitComplement

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport)
open Q9ModThreeRowCovariance (RowSupported rowSupported_chosenSupport rowSupported_map_iff)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9TransverseEigenOrbits
  (representative rowSupported_of_orbit_cover rowSupported_iff_orbit_cover)
open Q9TransverseEigenSupport (support rowSupported_iff_eigen)
open Q9TransverseSelfDual (code mem_code paritySign paritySign_ne_zero)
set_option linter.style.longLine false

open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
open private self_dual finrank_code from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit
open private actionAt axesAt actionAt_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion

set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3
local notation "flip" => BalancedCriticalSpectrum.flip

private theorem support_subset_of_vanishes {f : Q 4 → 𝔽₃} {S : Finset (Q 4)}
    (hf : ∀ p ∉ S, f p = 0) : support f ⊆ S := by
  intro p hp
  by_contra h
  exact (mem_support.mp hp) (hf p h)

private theorem vanishes_of_support_subset {f : Q 4 → 𝔽₃} {S : Finset (Q 4)}
    (hf : support f ⊆ S) : ∀ p ∉ S, f p = 0 := by
  intro p hp
  by_contra h
  exact hp (hf (mem_support.mpr h))

private theorem rowSupported_support {f : Q 4 → 𝔽₃} (hf : f ∈ code) :
    RowSupported (support f) :=
  (rowSupported_iff_eigen _).mpr fun _ hp =>
    ⟨f, mem_support.mp hp, vanishes_of_support_subset Subset.rfl, (mem_code f).mp hf⟩

private theorem support_eq_of_shortened_line {S : Finset (Q 4)}
    (hline : finrank 𝔽₃ (shorten code S) = 1) {f g : Q 4 → 𝔽₃}
    (hf : f ∈ shorten code S) (hg : g ∈ shorten code S) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) :
    support f = support g := by
  let W := shorten code S
  let F : W := ⟨f, hf⟩
  let G : W := ⟨g, hg⟩
  have hF : F ≠ 0 := fun h => hf₀ (congrArg (fun x : W => x.val) h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' F hF).mp hline G
  have hval (p : Q 4) : a * f p = g p := congrArg (fun x : W => x.val p) ha
  have ha₀ : a ≠ 0 := by
    intro h
    apply hg₀
    funext p
    simpa [h] using (hval p).symm
  ext p
  rw [mem_support, mem_support, ← hval, mul_ne_zero_iff, and_iff_right ha₀]

/-- Every nonempty row-supported subset of a shortened line is the exact
support of each nonzero word on that line. -/
theorem eq_support_of_shortened_line {S T : Finset (Q 4)}
    (hline : finrank 𝔽₃ (shorten code S) = 1)
    (hTS : T ⊆ S) (hT : RowSupported T) (hT₀ : T.Nonempty)
    {g : Q 4 → 𝔽₃} (hg : g ∈ shorten code S) (hg₀ : g ≠ 0) :
    T = support g := by
  have hw (p : Q 4) (hp : p ∈ T) :
      ∃ f : Q 4 → 𝔽₃, f p ≠ 0 ∧ support f ⊆ T ∧ support f = support g := by
    obtain ⟨f, hfp, hzero, heigen⟩ := (rowSupported_iff_eigen T).mp hT p hp
    have hf : f ∈ shorten code S :=
      mem_shorten.mpr ⟨(mem_code f).mpr heigen, fun q hq => hzero q (fun h => hq (hTS h))⟩
    have hf₀ : f ≠ 0 := fun h => hfp (congrFun h p)
    exact ⟨f, hfp, support_subset_of_vanishes hzero,
      support_eq_of_shortened_line hline hf hg hf₀ hg₀⟩
  apply le_antisymm
  · intro p hp
    obtain ⟨f, hfp, _, heq⟩ := hw p hp
    rw [← heq]
    exact mem_support.mpr hfp
  · obtain ⟨p, hp⟩ := hT₀
    obtain ⟨f, _, hfT, heq⟩ := hw p hp
    simpa only [heq] using hfT

/-- The transverse cube action transported from masks to bank coordinates. -/
def bankAction (a : Fin 384) : Q 4 ≃ Q 4 :=
  (cubeMask.symm.trans (actionAt a)).trans cubeMask

private theorem bankAction_flip (a : Fin 384) (p : Q 4) (i : Fin 4) :
    bankAction a (flip p i) = flip (bankAction a p) (axesAt a i) := by
  obtain ⟨r, rfl⟩ := cubeMask.surjective p
  simp only [← decode_flip, bankAction, Equiv.trans_apply, Equiv.symm_apply_apply, actionAt_flip]

private theorem map_bankAction (T : Finset Mask) (a : Fin 384) :
    (T.map cubeMask.toEmbedding).map (bankAction a).toEmbedding =
      (T.map (actionAt a).toEmbedding).map cubeMask.toEmbedding := by
  simp only [map_map]
  congr 1
  ext r
  simp [bankAction]

/-- The bank support of representative `k` after cube action `a`. -/
def orbitBanks (k : Fin 7) (a : Fin 384) : Finset (Q 4) :=
  ((representative k).map (actionAt a).toEmbedding).map cubeMask.toEmbedding

private theorem orbitBanks_rowSupported (k : Fin 7) (a : Fin 384) :
    RowSupported (orbitBanks k a) :=
  rowSupported_of_orbit_cover _ fun _ hp => ⟨k, a, hp, Subset.rfl⟩

private theorem orbitBanks_nonempty (k : Fin 7) (a : Fin 384) : (orbitBanks k a).Nonempty := by
  have h : ∀ j, (representative j).Nonempty := by decide +kernel
  exact ((h k).map).map

/-- A full-support eight-bank line is a cube image of representative 3, 4 or 5. -/
theorem eight_line_orbit {g : Q 4 → 𝔽₃} (hg : g ∈ code)
    (hcard : (support g).card = 8) (hline : finrank 𝔽₃ (shorten code (support g)) = 1) :
    ∃ (k : Fin 7) (a : Fin 384), (k = 3 ∨ k = 4 ∨ k = 5) ∧ support g = orbitBanks k a := by
  let T := (support g).map cubeMask.symm.toEmbedding
  have hT : T.map cubeMask.toEmbedding = support g := by
    ext q
    simp [T, mem_map_equiv]
  have hrow : RowSupported (T.map cubeMask.toEmbedding) := hT.symm ▸ rowSupported_support hg
  have hnonempty : (support g).Nonempty := card_pos.mp (by omega)
  have hn : T.Nonempty := hnonempty.map
  obtain ⟨p, hp⟩ := hn
  obtain ⟨k, a, _, hsub⟩ := (rowSupported_iff_orbit_cover T).mp hrow p hp
  have hsub' : orbitBanks k a ⊆ support g :=
    hT ▸ map_subset_map.mpr hsub
  have hg' : g ∈ shorten code (support g) :=
    mem_shorten.mpr ⟨hg, vanishes_of_support_subset Subset.rfl⟩
  have hg₀ : g ≠ 0 := by
    intro h
    simp [h, support] at hcard
  have heq := (eq_support_of_shortened_line hline hsub' (orbitBanks_rowSupported k a)
    (orbitBanks_nonempty k a) hg' hg₀).symm
  have hsize : (representative k).card = 8 := by
    simpa only [heq, orbitBanks, card_map] using hcard
  have hindex : ∀ j : Fin 7, (representative j).card = 8 → j = 3 ∨ j = 4 ∨ j = 5 := by
    decide +kernel
  exact ⟨k, a, hindex k hsize, heq⟩

/-- Self-duality gives rank one on the complementary banks of an eight-bank line. -/
theorem finrank_complement_of_eight_line {S : Finset (Q 4)} (hcard : S.card = 8)
    (hline : finrank 𝔽₃ (shorten code S) = 1) :
    finrank 𝔽₃ (shorten code Sᶜ) = 1 := by
  have hd := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    paritySign paritySign_ne_zero code self_dual S
  rw [hline, finrank_code, hcard] at hd
  omega

private def complementMasks (k : Fin 7) : Finset Mask :=
  match k.val with
  | 3 => {7, 11, 13, 14, 15}
  | 4 => {0, 4, 9, 10, 13, 14}
  | 5 => {0, 1, 2, 5, 10, 13, 14, 15}
  | _ => ∅

/-- The bank support of the complementary line in each eight-bank orbit. -/
def complementBanks (k : Fin 7) (a : Fin 384) : Finset (Q 4) :=
  ((complementMasks k).map (actionAt a).toEmbedding).map cubeMask.toEmbedding

private theorem complement_masks_image_three :
    complementMasks 3 = (representative 0).map (actionAt 15).toEmbedding := by
  decide +kernel

private theorem complement_masks_image_four :
    complementMasks 4 = (representative 1).map (actionAt 200).toEmbedding := by
  decide +kernel

private theorem complement_masks_image_five :
    complementMasks 5 = (representative 5).map (actionAt 6).toEmbedding := by
  decide +kernel

private theorem complementBanks_subset {k : Fin 7} (a : Fin 384) :
    complementBanks k a ⊆ (orbitBanks k a)ᶜ := by
  have h : ∀ j : Fin 7, complementMasks j ⊆ (representative j)ᶜ := by decide +kernel
  intro p hp
  simpa only [complementBanks, orbitBanks, mem_map_equiv, mem_compl] using
    (h k (by simpa only [complementBanks, mem_map_equiv] using hp) :
      (actionAt a).symm (cubeMask.symm p) ∈ (representative k)ᶜ)

private theorem complementBanks_rowSupported {k : Fin 7} (a : Fin 384)
    (hk : k = 3 ∨ k = 4 ∨ k = 5) : RowSupported (complementBanks k a) := by
  have hbase : RowSupported ((complementMasks k).map cubeMask.toEmbedding) := by
    rcases hk with rfl | rfl | rfl
    · rw [complement_masks_image_three]
      exact orbitBanks_rowSupported 0 15
    · rw [complement_masks_image_four]
      exact orbitBanks_rowSupported 1 200
    · rw [complement_masks_image_five]
      exact orbitBanks_rowSupported 5 6
  rw [complementBanks, ← map_bankAction]
  exact (rowSupported_map_iff (bankAction a) (axesAt a) (bankAction_flip a) _).mpr hbase

private theorem complementBanks_nonempty {k : Fin 7} (a : Fin 384)
    (hk : k = 3 ∨ k = 4 ∨ k = 5) : (complementBanks k a).Nonempty := by
  have h : ∀ j : Fin 7, (j = 3 ∨ j = 4 ∨ j = 5) → (complementMasks j).Nonempty := by
    decide +kernel
  exact ((h k hk).map).map

/-- Every nonzero word of the complementary shortened line has exactly the
support obtained from the corresponding transported representative. -/
theorem eight_line_complement {k : Fin 7} (a : Fin 384) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    (hline : finrank 𝔽₃ (shorten code (orbitBanks k a)) = 1) :
    let W := shorten code (orbitBanks k a)ᶜ
    finrank 𝔽₃ W = 1 ∧ (∃ f ∈ W, f ≠ 0) ∧
      ∀ f ∈ W, f ≠ 0 → support f = complementBanks k a := by
  have hsize : ∀ j : Fin 7, (j = 3 ∨ j = 4 ∨ j = 5) → (representative j).card = 8 := by
    decide +kernel
  have hW := finrank_complement_of_eight_line
    (show (orbitBanks k a).card = 8 by simpa only [orbitBanks, card_map] using hsize k hk) hline
  have hnonempty := complementBanks_nonempty a hk
  have hrow := complementBanks_rowSupported a hk
  have hsub := complementBanks_subset (k := k) a
  have hpick := hnonempty
  obtain ⟨p, hp⟩ := hpick
  obtain ⟨f, hfp, hzero, heigen⟩ := (rowSupported_iff_eigen _).mp hrow p hp
  have hf : f ∈ shorten code (orbitBanks k a)ᶜ :=
    mem_shorten.mpr ⟨(mem_code f).mpr heigen, fun q hq => hzero q (fun h => hq (hsub h))⟩
  refine ⟨hW, ⟨f, hf, fun h => hfp (congrFun h p)⟩, fun g hg hg₀ => ?_⟩
  exact (eq_support_of_shortened_line hW hsub hrow hnonempty hg hg₀).symm

#print axioms eight_line_orbit
#print axioms eight_line_complement

/-- An induced eight-cycle, with indices taken modulo eight. -/
def InducedEightCycle (S : Finset (Q 4)) : Prop :=
  ∃ e : Fin 8 ↪ Q 4, univ.map e = S ∧
    ∀ i j, (∃ d : Fin 4, flip (e i) d = e j) ↔ j = i + 1 ∨ i = j + 1

private theorem inducedEightCycle_map {S : Finset (Q 4)} (h : InducedEightCycle S)
    (a : Fin 384) : InducedEightCycle (S.map (bankAction a).toEmbedding) := by
  obtain ⟨e, he, hadj⟩ := h
  refine ⟨e.trans (bankAction a).toEmbedding, by rw [← map_map, he], fun i j => ?_⟩
  rw [← hadj]
  change (∃ d : Fin 4, flip (bankAction a (e i)) d = bankAction a (e j)) ↔
    (∃ d : Fin 4, flip (e i) d = e j)
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨(axesAt a).symm d, (bankAction a).injective ?_⟩
    simpa only [bankAction_flip, Equiv.apply_symm_apply] using hd
  · rintro ⟨d, hd⟩
    exact ⟨axesAt a d, (bankAction_flip a (e i) d).symm.trans (congrArg (bankAction a) hd)⟩

private def cycleWord : Fin 8 → Q 4 :=
  fun i => cubeMask (![3, 7, 6, 4, 12, 8, 9, 11] i)

private theorem cycleWord_injective : Function.Injective cycleWord := by
  change ∀ i j, cycleWord i = cycleWord j → i = j
  decide +kernel

private theorem representative_five_cycle :
    InducedEightCycle ((representative 5).map cubeMask.toEmbedding) := by
  refine ⟨⟨cycleWord, cycleWord_injective⟩, ?_, ?_⟩
  · decide +kernel
  · change ∀ i j : Fin 8, (∃ d : Fin 4, flip (cycleWord i) d = cycleWord j) ↔
      j = i + 1 ∨ i = j + 1
    decide +kernel

private theorem orbit_five_cycle (a : Fin 384) : InducedEightCycle (orbitBanks 5 a) := by
  rw [orbitBanks, ← map_bankAction]
  exact inducedEightCycle_map representative_five_cycle a

private theorem complement_five_cycle (a : Fin 384) :
    InducedEightCycle (complementBanks 5 a) := by
  rw [complementBanks, ← map_bankAction, complement_masks_image_five]
  exact inducedEightCycle_map (orbit_five_cycle 6) a

private theorem complement_five_eq (a : Fin 384) :
    complementBanks 5 a = (orbitBanks 5 a)ᶜ := by
  have h : complementMasks 5 = (representative 5)ᶜ := by decide +kernel
  ext p
  simp only [complementBanks, orbitBanks, mem_map_equiv, h, mem_compl]

private theorem map_star (a : Fin 384) (p : Q 4) :
    (star p).map (bankAction a).toEmbedding = star (bankAction a p) := by
  change (insert p (univ.image (flip p))).map (bankAction a).toEmbedding =
    insert (bankAction a p) (univ.image (flip (bankAction a p)))
  rw [map_insert]
  congr 1
  ext q
  simp only [mem_map, mem_image, mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨axesAt a d, (bankAction_flip a p d).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨flip p ((axesAt a).symm d), ⟨_, rfl⟩, ?_⟩
    simp only [bankAction_flip, Equiv.apply_symm_apply]

private theorem complement_three_is_star (a : Fin 384) :
    complementBanks 3 a = star (bankAction a (cubeMask 15)) := by
  have h : (complementMasks 3).map cubeMask.toEmbedding = star (cubeMask 15) := by
    decide +kernel
  rw [complementBanks, ← map_bankAction, h, map_star]

private theorem four_holes (a : Fin 384) (p : Q 4)
    (hp : p ∉ orbitBanks 4 a) (hq : p ∉ complementBanks 4 a) :
    p = bankAction a (cubeMask 2) ∨ p = bankAction a (cubeMask 15) := by
  have h : ∀ q : Mask, q ∉ representative 4 → q ∉ complementMasks 4 → q = 2 ∨ q = 15 := by
    decide +kernel
  obtain ⟨q, rfl⟩ := (bankAction a).surjective p
  obtain ⟨r, rfl⟩ := cubeMask.surjective q
  have hr := h r
    (by simpa only [orbitBanks, mem_map_equiv, bankAction, Equiv.trans_apply,
      Equiv.symm_apply_apply] using hp)
    (by simpa only [complementBanks, mem_map_equiv, bankAction, Equiv.trans_apply,
      Equiv.symm_apply_apply] using hq)
  rcases hr with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem star_of_four_hole (a : Fin 384) {P : Finset (Q 4)}
    (hP : orbitBanks 4 a ⊆ P) {r s : Mask}
    (hstar : star (cubeMask s) ⊆ insert (cubeMask r) ((representative 4).map cubeMask.toEmbedding))
    (hr : bankAction a (cubeMask r) ∈ P) : star (bankAction a (cubeMask s)) ⊆ P := by
  have hm :
      (star (cubeMask s)).map (bankAction a).toEmbedding ⊆
        (insert (cubeMask r) ((representative 4).map cubeMask.toEmbedding)).map
          (bankAction a).toEmbedding := map_subset_map.mpr hstar
  rw [map_star, map_insert, map_bankAction] at hm
  exact hm.trans (insert_subset hr hP)

private theorem four_pure_star {A B : Finset (Q 4)} (a : Fin 384)
    (hA : orbitBanks 4 a ⊆ A \ B) (hB : B = complementBanks 4 a)
    (hpure : (A \ B).card + (B \ A).card = 13)
    (hmixed : (A ∩ B).card ≠ 1) : ∃ p, star p ⊆ A \ B := by
  have hsizeA : (orbitBanks 4 a).card = 8 := by
    simpa only [orbitBanks, card_map] using (show (representative 4).card = 8 by decide +kernel)
  have hsizeB : B.card = 6 := by
    rw [hB, complementBanks, card_map, card_map]
    decide +kernel
  have hlt : (orbitBanks 4 a).card < (A \ B).card := by
    have hle := card_le_card hA
    have hsum := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hsum
    omega
  obtain ⟨p, hp⟩ := sdiff_nonempty_of_card_lt_card hlt
  obtain ⟨hP, hn⟩ := mem_sdiff.mp hp
  have hBn := (mem_sdiff.mp hP).2
  rw [hB] at hBn
  rcases four_holes a p hn hBn with rfl | rfl
  · exact ⟨bankAction a (cubeMask 3), star_of_four_hole a hA (by decide +kernel) hP⟩
  · exact ⟨bankAction a (cubeMask 7), star_of_four_hole a hA (by decide +kernel) hP⟩

open Classical in
private theorem chosenSupport_eq_complementBanks {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hn : (chosenSupport C b).Nonempty)
    {k : Fin 7} (a : Fin 384) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    (hline : finrank 𝔽₃ (shorten code (orbitBanks k a)) = 1)
    (hC : chosenSupport C b ⊆ (orbitBanks k a)ᶜ) :
    chosenSupport C b = complementBanks k a := by
  obtain ⟨hW, ⟨g, hg, hg₀⟩, hsupport⟩ := eight_line_complement a hk hline
  exact (eq_support_of_shortened_line hW hC (rowSupported_chosenSupport hr hb) hn hg hg₀).trans
    (hsupport g hg hg₀)

set_option maxHeartbeats 800000 in
open Classical in
/-- In a thirteen-pure candidate, an eight-bank pure line forces a pure star
or two complementary induced eight-cycles with exactly three mixed banks. -/
theorem eight_pure_line_star_or_cycles {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hcB : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hBn : (chosenSupport B b).Nonempty)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    {g : Q 4 → 𝔽₃} (hg : g ∈ code)
    (hcard : (support g).card = 8) (hline : finrank 𝔽₃ (shorten code (support g)) = 1)
    (hP : support g ⊆ chosenSupport R b \ chosenSupport B b) :
    (∃ p : Q 4, insert p (univ.image (flip p)) ⊆ chosenSupport R b \ chosenSupport B b) ∨
      (chosenSupport R b \ chosenSupport B b = (chosenSupport B b)ᶜ ∧
        InducedEightCycle (chosenSupport R b \ chosenSupport B b) ∧
        InducedEightCycle (chosenSupport B b) ∧
        (chosenSupport R b ∩ chosenSupport B b).card = 3) := by
  obtain ⟨k, a, hk, hS⟩ := eight_line_orbit hg hcard hline
  rw [hS] at hP hcard hline
  have hsep : chosenSupport B b ⊆ (orbitBanks k a)ᶜ := by
    intro p hp
    exact mem_compl.mpr fun h => (mem_sdiff.mp (hP h)).2 hp
  have heqB := chosenSupport_eq_complementBanks hb hB hBn a hk hline hsep
  rcases hk with rfl | rfl | rfl
  · have hstar : star (bankAction a (cubeMask 15)) ⊆ (orbitBanks 3 a)ᶜ := by
      rw [← complement_three_is_star]
      exact complementBanks_subset a
    exact False.elim (Q9PureCircuitComplement.no_connected_complement_of_eight_line
      hb hB hcB hBn _ hcard hline hstar hsep)
  · have hmixed := Q9TransverseOverlap.no_single_mixed b hr hb hR hB
    exact Or.inl (four_pure_star a hP heqB hpure hmixed)
  · have hcompl : orbitBanks 5 a = (chosenSupport B b)ᶜ := by
      rw [heqB, complement_five_eq, compl_compl]
    have heqP : chosenSupport R b \ chosenSupport B b = orbitBanks 5 a := by
      refine le_antisymm ?_ hP
      rw [hcompl]
      exact fun _ hp => mem_compl.mpr (mem_sdiff.mp hp).2
    have hsizeB : (chosenSupport B b).card = 8 := by
      rw [heqB, complementBanks, card_map, card_map]
      decide +kernel
    have hsum := card_sdiff_add_card_inter (chosenSupport B b) (chosenSupport R b)
    rw [inter_comm (chosenSupport B b), hsizeB] at hsum
    rw [heqP, hcard] at hpure
    exact Or.inr ⟨heqP.trans hcompl, heqP.symm ▸ orbit_five_cycle a,
      heqB.symm ▸ complement_five_cycle a, by omega⟩

#print axioms eight_pure_line_star_or_cycles

end Q9EightCircuitComplement
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
