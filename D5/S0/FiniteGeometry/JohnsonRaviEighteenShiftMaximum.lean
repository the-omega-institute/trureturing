/- GID: D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for eighteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviSeventeenShiftMaximum
import D5.S0.FiniteGeometry.JohnsonRaviEighteenCertificate
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The ternary additive-triple maximum for eighteen shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module
open EighteenCertificate (eighteenDeficit strongNine SevenLowExceptional ElevenExceptional)
open SeventeenCertificate (seventeenDeficit)

namespace Eighteen

private theorem horizontal_deficit_eq_sum (D : Finset Cube) (C : Finset (Cube × F)) :
    D.card * C.card - shiftTripleCount (cubeHorizontal D) C =
      ∑ a ∈ D, (C.card - shiftCount C (a, 0)) := by
  rw [cubeHorizontal, shiftTripleCount_eq_sum_shiftCount, sum_map,
    Finset.sum_tsub_distrib _ (fun a _ => shiftCount_le_card C (a, 0)), sum_const,
    nsmul_eq_mul]
  rfl

private theorem directional_deficit_compl (C : Finset (Cube × F)) (a : Cube × F) :
    Cᶜ.card - shiftCount Cᶜ a = C.card - shiftCount C a := by
  have h := complement_shiftCount C a
  have hC : C.card ≤ 81 := C.card_le_univ.trans_eq (by decide)
  rw [card_compl, show Fintype.card (Cube × F) = 81 by decide]
  omega

private theorem seven_deficit_eq (D : Finset Cube) (C : Finset (Cube × F))
    (hD : D.card = 7) (hzero : 0 ∈ D) (hneg : ∀ a ∈ D, -a ∈ D)
    (h₁ : cubeFirst ∈ D) (h₂ : cubeSecond ∈ D) (h₃ : cubeThird ∈ D) :
    7 * C.card - shiftTripleCount (cubeHorizontal D) C =
      2 * ((C.card - shiftCount C (cubeFirst, 0)) +
        (C.card - shiftCount C (cubeSecond, 0)) +
        (C.card - shiftCount C (cubeThird, 0))) := by
  have hset := eq_of_subset_of_card_le (cubeSeven_subset D hzero hneg h₁ h₂ h₃)
    (show D.card ≤ cubeSevenShifts.card by rw [hD]; decide)
  rw [← hset, cubeHorizontal, cubeSeven_score _ _ rfl (fun a => by
    change (-a, (0 : F)) = -(a, (0 : F))
    simp)]
  change 7 * C.card - (C.card + 2 * (shiftCount C (cubeFirst, 0) +
    shiftCount C (cubeSecond, 0) + shiftCount C (cubeThird, 0))) = _
  have h₁' := shiftCount_le_card C (cubeFirst, 0)
  have h₂' := shiftCount_le_card C (cubeSecond, 0)
  have h₃' := shiftCount_le_card C (cubeThird, 0)
  omega

private theorem small_slice_score_and_support (S : Finset Cube)
    (hS : S.card ≤ 1 ∨ S.card = 3) :
    exceptionalSliceScore S ≤ (if S.card = 3 then 3 else 0) ∧
      (exceptionalSliceScore S = (if S.card = 3 then 3 else 0) →
        exceptionalSliceSupport S ≤ if S.card = 3 then 1 else 0) := by
  have h := independent_triple_cube S
  rcases hS with hsmall | hthree
  · have hzero : S.card = 0 ∨ S.card = 1 := by omega
    have hprofile : independentTripleDeficit (S.card : ZMod 27) = 6 * S.card := by
      rcases hzero with h0 | h1
      · rw [h0]
        decide
      · rw [h1]
        decide
    rw [hprofile] at h
    have hn : S.card ≠ 3 := by omega
    simp only [hn, ite_false, exceptionalSliceScore, exceptionalSliceSupport]
    omega
  · rw [hthree]
    simp only [ite_true]
    have hprofile : independentTripleDeficit (S.card : ZMod 27) = 12 := by
      rw [hthree]
      decide
    rw [hprofile, hthree] at h
    refine ⟨?_, fun hs => ?_⟩
    · unfold exceptionalSliceScore
      omega
    · have hs' := exceptional_slice_support S (Or.inr hthree) (hs.trans hthree.symm)
      simpa [hthree] using hs'

private theorem seven_small_013 (C : Finset (Cube × F))
    (hocc : (slice C 0).card + (slice C 1).card + (slice C 2).card = 4 ∧
      min (slice C 0).card (min (slice C 1).card (slice C 2).card) = 0 ∧
      max (slice C 0).card (max (slice C 1).card (slice C 2).card) = 3)
    (h₁ : C.card - shiftCount C (cubeFirst, 0) ≤ 3)
    (h₂ : C.card - shiftCount C (cubeSecond, 0) ≤ 3)
    (h₃ : C.card - shiftCount C (cubeThird, 0) ≤ 3) :
    20 ≤ 2 * ((C.card - shiftCount C (cubeFirst, 0)) +
      (C.card - shiftCount C (cubeSecond, 0)) +
      (C.card - shiftCount C (cubeThird, 0))) := by
  have hcard : C.card = 4 := (card_eq_sum_cube_slices C).trans hocc.1
  obtain ⟨htotal, hmin, hmax⟩ := hocc
  have h0 := small_slice_score_and_support (slice C 0) (by omega)
  have h1 := small_slice_score_and_support (slice C 1) (by omega)
  have h2 := small_slice_score_and_support (slice C 2) (by omega)
  rw [horizontal_count_eq_sum_slices, hcard] at h₁ h₂ h₃
  simp only [horizontal_count_eq_sum_slices, hcard]
  by_contra! hbad
  have hlimits :
      (if (slice C 0).card = 3 then 3 else 0) +
      (if (slice C 1).card = 3 then 3 else 0) +
      (if (slice C 2).card = 3 then 3 else 0) = 3 := by
    split <;> split <;> split <;> omega
  have hsupportLimit :
      (if (slice C 0).card = 3 then 1 else 0) +
      (if (slice C 1).card = 3 then 1 else 0) +
      (if (slice C 2).card = 3 then 1 else 0) = 1 := by
    split <;> split <;> split <;> omega
  have hsat : exceptionalSliceScore (slice C 0) + exceptionalSliceScore (slice C 1) +
      exceptionalSliceScore (slice C 2) = 3 := by
    have := h0.1
    have := h1.1
    have := h2.1
    unfold exceptionalSliceScore at h0 h1 h2 ⊢
    omega
  have hsupport : exceptionalSliceSupport (slice C 0) + exceptionalSliceSupport (slice C 1) +
      exceptionalSliceSupport (slice C 2) ≤ 1 := by
    have := h0.2 (by have := h0.1; have := h1.1; have := h2.1; omega)
    have := h1.2 (by have := h0.1; have := h1.1; have := h2.1; omega)
    have := h2.2 (by have := h0.1; have := h1.1; have := h2.1; omega)
    omega
  have hone (a b c : ℕ) (h : 0 < a + b + c) :
      1 ≤ min 1 a + min 1 b + min 1 c := by omega
  have p₁ := hone _ _ _ (show 0 < shiftCount (slice C 0) cubeFirst +
    shiftCount (slice C 1) cubeFirst + shiftCount (slice C 2) cubeFirst by omega)
  have p₂ := hone _ _ _ (show 0 < shiftCount (slice C 0) cubeSecond +
    shiftCount (slice C 1) cubeSecond + shiftCount (slice C 2) cubeSecond by omega)
  have p₃ := hone _ _ _ (show 0 < shiftCount (slice C 0) cubeThird +
    shiftCount (slice C 1) cubeThird + shiftCount (slice C 2) cubeThird by omega)
  unfold exceptionalSliceSupport at hsupport
  omega -splitMinMax

/-- A fiber with slice sizes (0,1,3) or (24,26,27), in any order,
has horizontal deficit at least 20 under the cap 3. -/
private theorem seven_fiber_deficit_013 (D : Finset Cube) (C : Finset (Cube × F))
    (hD : D.card = 7) (hzero : 0 ∈ D) (hneg : ∀ a ∈ D, -a ∈ D)
    (h₁ : cubeFirst ∈ D) (h₂ : cubeSecond ∈ D) (h₃ : cubeThird ∈ D)
    (hcap : ∀ a ∈ D, C.card - shiftCount C (a, 0) ≤ 3)
    (hocc : let a := (slice C 0).card; let b := (slice C 1).card
            let c := (slice C 2).card
            (a + b + c = 4 ∧ min a (min b c) = 0 ∧ max a (max b c) = 3) ∨
            (a + b + c = 77 ∧ min a (min b c) = 24 ∧ max a (max b c) = 27)) :
    20 ≤ 7 * C.card - shiftTripleCount (cubeHorizontal D) C := by
  rw [seven_deficit_eq D C hD hzero hneg h₁ h₂ h₃]
  dsimp only at hocc
  obtain hsmall | ⟨htotal, hmin, hmax⟩ := hocc
  · exact seven_small_013 C hsmall (hcap _ h₁) (hcap _ h₂) (hcap _ h₃)
  have hsmall : (slice Cᶜ 0).card + (slice Cᶜ 1).card + (slice Cᶜ 2).card = 4 ∧
      min (slice Cᶜ 0).card (min (slice Cᶜ 1).card (slice Cᶜ 2).card) = 0 ∧
      max (slice Cᶜ 0).card (max (slice Cᶜ 1).card (slice Cᶜ 2).card) = 3 := by
    simp only [exceptional_slice_compl_card]
    have hbound (z : F) : (slice C z).card ≤ 27 :=
      (slice C z).card_le_univ.trans_eq card_cube
    have := hbound 0
    have := hbound 1
    have := hbound 2
    omega
  simpa only [directional_deficit_compl] using seven_small_013 Cᶜ hsmall
    (by rw [directional_deficit_compl]; exact hcap _ h₁)
    (by rw [directional_deficit_compl]; exact hcap _ h₂)
    (by rw [directional_deficit_compl]; exact hcap _ h₃)

private theorem horizontal_deficit_even (D : Finset Cube) (C : Finset (Cube × F))
    (hneg : ∀ a ∈ D, -a ∈ D) :
    (D.card * C.card - shiftTripleCount (cubeHorizontal D) C) % 2 = 0 := by
  rw [horizontal_deficit_eq_sum]
  have hsum : (∑ a ∈ D, ((C.card - shiftCount C (a, 0) : ℕ) : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun a _ => -a) ?_ ?_ hneg (fun a _ => neg_neg a)
    · intro a _
      rw [show (-a, (0 : F)) = -(a, (0 : F)) by simp, shiftCount_neg]
      exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    · intro a _ hnonzero hfixed
      have ha := (by decide : ∀ a : Cube, -a = a → a = 0) a hfixed
      subst a
      apply hnonzero
      change ((C.card - shiftCount C 0 : ℕ) : ZMod 2) = 0
      simp
  rw [← Nat.cast_sum] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum |> Nat.mod_eq_zero_of_dvd

private theorem differences_mem_of_saturation (D S : Finset Cube)
    (hsat : shiftTripleCount D S = S.card ^ 2) :
    ∀ x ∈ S, ∀ y ∈ S, x - y ∈ D := by
  have hsum := Finset.sum_sdiff (f := shiftCount S) (subset_univ D)
  rw [← shiftTripleCount_eq_sum_shiftCount D S,
    ← shiftTripleCount_eq_sum_shiftCount univ S, shiftTripleCount_univ, hsat] at hsum
  have hzero : ∑ a ∈ univ \ D, shiftCount S a = 0 := by omega
  intro x hx y hy
  by_contra hd
  have hpos : 0 < shiftCount S (x - y) :=
    Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, by simpa using hx⟩⟩
  have hz := Finset.sum_eq_zero_iff.mp hzero (x - y) (by simp [hd])
  omega

-- The standard tetrahedron yields zero and twelve nonzero ordered differences.
private def standardTetrahedron : Finset (Fin 3 → F) :=
  {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}

private theorem standardTetrahedron_diff_card :
    ((standardTetrahedron ×ˢ standardTetrahedron).image (fun p => p.1 - p.2)).card = 13 := by
  decide +kernel

private theorem tetrahedron_differences_le (D S : Finset Cube) (p : Cube) (hp : p ∈ S)
    (v : Fin 3 → Cube) (hv : LinearIndependent F v)
    (hpoints : ∀ i, v i + p ∈ S)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ D) :
    13 ≤ D.card := by
  let L := Fintype.linearCombination F v
  have hL : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  have hsingle (i : Fin 3) : L (Pi.single i 1) = v i := by
    change (Fintype.linearCombination F v) (Pi.single i 1) = v i
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hmem (u : Fin 3 → F) (hu : u ∈ standardTetrahedron) : L u + p ∈ S := by
    simp only [standardTetrahedron, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · simpa using hp
    all_goals rw [hsingle]; exact hpoints _
  let T := (standardTetrahedron ×ˢ standardTetrahedron).image (fun q => q.1 - q.2)
  have hsub : T.image L ⊆ D := by
    intro a ha
    obtain ⟨_, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hu
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have h := hdiff _ (hmem x hx) _ (hmem y hy)
    simpa only [add_sub_add_right_eq_sub, map_sub] using h
  have h := card_le_card hsub
  rwa [card_image_of_injective _ hL, standardTetrahedron_diff_card] at h

private theorem saturated_differences_lie_in_proper_submodule (D S : Finset Cube)
    (hD : D.card = 11) (hp : S.Nonempty)
    (hsat : shiftTripleCount D S = S.card ^ 2) :
    ∃ P : Submodule F Cube, P ≠ ⊤ ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ P := by
  classical
  obtain ⟨p, hp⟩ := hp
  let V : Set Cube := Set.range (fun x : ↥S => (x : Cube) - p)
  let P := Submodule.span F V
  refine ⟨P, ?_, ?_⟩
  · intro htop
    obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent F V
    let := Fintype.ofFinite b
    have hrange : Set.range ((↑) : b → Cube) = b := Subtype.range_coe
    have hsp : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → Cube)) := by
      rw [hrange, hspan, show Submodule.span F V = ⊤ from htop]
    have hdim : Module.finrank F Cube = 3 := by
      change Module.finrank F ((F × F) × F) = 3
      simp only [Module.finrank_prod, Module.finrank_self]
    have hcard : Fintype.card b = 3 :=
      (Module.finrank_eq_card_basis (Basis.mk hind hsp)).symm.trans hdim
    let e := (Fintype.equivFinOfCardEq hcard).symm
    let v : Fin 3 → Cube := Subtype.val ∘ e
    have hv : LinearIndependent F v := hind.comp e e.injective
    have hpoints (i : Fin 3) : v i + p ∈ S := by
      obtain ⟨x, hx⟩ := hb (e i).property
      change (x : Cube) - p = v i at hx
      rw [← hx, sub_add_cancel]
      exact x.property
    have h := tetrahedron_differences_le D S p hp v hv hpoints
      (differences_mem_of_saturation D S hsat)
    omega
  · intro x hx y hy
    have hx' : x - p ∈ P := Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    have hy' : y - p ∈ P := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    simpa only [sub_sub_sub_cancel_right] using P.sub_mem hx' hy'

private theorem shiftCount_eq_zero_of_differences (S : Finset Cube) (a : Cube)
    (P : Submodule F Cube) (ha : a ∉ P)
    (hdiffs : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ P) :
    shiftCount S a = 0 := by
  by_contra hz
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hx, hax⟩ := mem_filter.mp hx
  exact ha (by simpa using hdiffs (a + x) hax x hx)

private theorem singleton_differences (S : Finset Cube) (hS : S.card = 1)
    (P : Submodule F Cube) : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ P := by
  obtain ⟨v, rfl⟩ := card_eq_one.mp hS
  intro x hx y hy
  rw [mem_singleton.mp hx, mem_singleton.mp hy, sub_self]
  exact P.zero_mem

private theorem eleven_small_slices (D A B T : Finset Cube) (hD : D.card = 11)
    (hspan : Submodule.span F (D : Set Cube) = ⊤)
    (hA : A.card = 1) (hB : B.card = 1) (hT : T.card = 9)
    (hcap : ∀ a ∈ D, 11 - (shiftCount A a + shiftCount B a + shiftCount T a) ≤ 8) :
    38 < 121 - (shiftTripleCount D A + shiftTripleCount D B + shiftTripleCount D T) := by
  have hAscore := cube_omitted_upper D A
  have hBscore := cube_omitted_upper D B
  have hTscore := cube_omitted_upper D T
  rw [hA] at hAscore
  rw [hB] at hBscore
  rw [hT] at hTscore
  norm_num at hAscore hBscore hTscore
  by_contra! hbad
  have hsat : shiftTripleCount D T = T.card ^ 2 := by
    rw [hT]
    omega
  obtain ⟨P, hproper, hdiffs⟩ := saturated_differences_lie_in_proper_submodule D T hD
    (card_pos.mp (by omega)) hsat
  obtain ⟨a, ha, hout⟩ : ∃ a ∈ D, a ∉ P := by
    by_contra! hin
    exact hproper (top_le_iff.mp (hspan ▸ Submodule.span_le.mpr hin))
  have hzeroA := shiftCount_eq_zero_of_differences A a P hout (singleton_differences A hA P)
  have hzeroB := shiftCount_eq_zero_of_differences B a P hout (singleton_differences B hB P)
  have hzeroT := shiftCount_eq_zero_of_differences T a P hout hdiffs
  have h := hcap a ha
  omega

private theorem eleven_small_fiber (D : Finset Cube) (C : Finset (Cube × F))
    (hD : D.card = 11) (hspan : Submodule.span F (D : Set Cube) = ⊤)
    (hcap : ∀ a ∈ D, C.card - shiftCount C (a, 0) ≤ 8)
    (hocc : (slice C 0).card + (slice C 1).card + (slice C 2).card = 11 ∧
      min (slice C 0).card (min (slice C 1).card (slice C 2).card) = 1 ∧
      max (slice C 0).card (max (slice C 1).card (slice C 2).card) = 9) :
    38 < 11 * C.card - shiftTripleCount (cubeHorizontal D) C := by
  have hcard : C.card = 11 := (card_eq_sum_cube_slices C).trans hocc.1
  simp only [hcard, horizontal_count_eq_sum_slices] at hcap
  rw [hcard, cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum]
  change 38 < 121 - (shiftTripleCount D (slice C 0) +
    shiftTripleCount D (slice C 1) + shiftTripleCount D (slice C 2))
  have hcases :
      ((slice C 0).card = 1 ∧ (slice C 1).card = 1 ∧ (slice C 2).card = 9) ∨
      ((slice C 0).card = 1 ∧ (slice C 2).card = 1 ∧ (slice C 1).card = 9) ∨
      ((slice C 1).card = 1 ∧ (slice C 2).card = 1 ∧ (slice C 0).card = 9) := by omega
  rcases hcases with ⟨hA, hB, hT⟩ | ⟨hA, hB, hT⟩ | ⟨hA, hB, hT⟩
  · exact eleven_small_slices D _ _ _ hD hspan hA hB hT hcap
  · simpa only [add_assoc, add_comm, add_left_comm] using
      eleven_small_slices D _ _ _ hD hspan hA hB hT (by
        simpa only [add_assoc, add_comm, add_left_comm] using hcap)
  · simpa only [add_assoc, add_comm, add_left_comm] using
      eleven_small_slices D _ _ _ hD hspan hA hB hT (by
        simpa only [add_assoc, add_comm, add_left_comm] using hcap)

/-- A fiber with slice sizes (1,1,9) or (18,26,26), in any order,
has horizontal deficit at least 40 for an opposite-closed spanning
eleven-shift prefix under the cap 8. -/
private theorem eleven_fiber_deficit_119 (D : Finset Cube) (C : Finset (Cube × F))
    (hD : D.card = 11) (hneg : ∀ a ∈ D, -a ∈ D)
    (hspan : Submodule.span F (D : Set Cube) = ⊤)
    (hcap : ∀ a ∈ D, C.card - shiftCount C (a, 0) ≤ 8)
    (hocc : let a := (slice C 0).card; let b := (slice C 1).card
            let c := (slice C 2).card
            (a + b + c = 11 ∧ min a (min b c) = 1 ∧ max a (max b c) = 9) ∨
            (a + b + c = 70 ∧ min a (min b c) = 18 ∧ max a (max b c) = 26)) :
    40 ≤ 11 * C.card - shiftTripleCount (cubeHorizontal D) C := by
  have heven := horizontal_deficit_even D C hneg
  rw [hD] at heven
  suffices h : 38 < 11 * C.card - shiftTripleCount (cubeHorizontal D) C by omega
  dsimp only at hocc
  obtain hsmall | ⟨htotal, hmin, hmax⟩ := hocc
  · exact eleven_small_fiber D C hD hspan hcap hsmall
  have hsmall : (slice Cᶜ 0).card + (slice Cᶜ 1).card + (slice Cᶜ 2).card = 11 ∧
      min (slice Cᶜ 0).card (min (slice Cᶜ 1).card (slice Cᶜ 2).card) = 1 ∧
      max (slice Cᶜ 0).card (max (slice Cᶜ 1).card (slice Cᶜ 2).card) = 9 := by
    simp only [exceptional_slice_compl_card]
    omega
  have h := eleven_small_fiber D Cᶜ hD hspan
    (fun a ha => by rw [directional_deficit_compl]; exact hcap a ha) hsmall
  rw [← hD, horizontal_deficit_eq_sum] at h ⊢
  simpa only [directional_deficit_compl] using h


/-- The occupancy of one horizontal slice in a four-dimensional fiber. -/
private noncomputable def sliceOccupancy (C : Finset (Cube × F)) (z : F) : Fin 28 :=
  ⟨(slice C z).card, ((slice C z).card_le_univ.trans_eq card_cube).trans_lt (by decide)⟩

/-- The strengthened horizontal row for a symmetric nine-shift set spanning the cube. -/
def NineHorizontal : Prop :=
  ∀ D C : Finset Cube, D.card = 9 → 0 ∈ D → (∀ d ∈ D, -d ∈ D) →
    Submodule.span F (D : Set Cube) = ⊤ →
    shiftTripleCount D C + strongNine C.card ≤ 9 * C.card

/-- The extra two units for the low-cap seven-shift occupancy pattern. -/
def SevenLowRefinement : Prop :=
  ∀ (D : Finset Cube) (C : Finset (Cube × F)) (q : ℕ), D = cubeSevenShifts →
    (∀ d ∈ D, C.card - shiftCount C (d, 0) ≤ q) →
    q ≤ 3 → SevenLowExceptional (sliceOccupancy C 0) (sliceOccupancy C 1) (sliceOccupancy C 2) →
    (∑ z : F, EighteenCertificate.horizontal 7 (slice C z).card) + 2 ≤
      7 * C.card - shiftTripleCount (cubeHorizontal D) C

/-- The extra two units for exceptional eleven-shift fibers under the directional cap. -/
def ElevenRefinement : Prop :=
  ∀ (D : Finset Cube) (C : Finset (Cube × F)) (q : ℕ),
    D.card = 11 → 0 ∈ D → (∀ d ∈ D, -d ∈ D) →
    q ≤ 8 → (∀ d ∈ D, C.card - shiftCount C (d, 0) ≤ q) →
    ElevenExceptional (sliceOccupancy C 0) (sliceOccupancy C 1) (sliceOccupancy C 2) →
    (∑ z : F, EighteenCertificate.horizontal 11 (slice C z).card) + 2 ≤
      11 * C.card - shiftTripleCount (cubeHorizontal D) C

private theorem subadditive : ∀ r t : ZMod 27,
    eighteenDeficit (r + t) ≤ eighteenDeficit r + eighteenDeficit t := by
  decide +kernel

private theorem increment : ∀ r : ZMod 27,
    eighteenDeficit r = seventeenDeficit r + min (cyclicDistance r) 9 := by
  decide +kernel

private theorem formula (t : ℕ) :
    18 * t - eighteenDeficit (t : ZMod 27) =
      18 * (t - t % 27) + (t % 27) ^ 2 -
        9 * max (t % 27 - 9) (2 * (t % 27) - 27) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + eighteenDeficit r = 18 * r.val + 9 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

private theorem cube_upper (D C : Finset Cube) (hD : D.card = 18) :
    shiftTripleCount D C + eighteenDeficit (C.card : ZMod 27) ≤ 18 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + eighteenDeficit (m.val : ZMod 27) = 18 * m.val + 9 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 9 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

private theorem residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount (cubeInitialSegment 18) (cubeInitialSegment r.val) +
        eighteenDeficit r = 18 * r.val := by
  decide +kernel

private theorem attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 18 ∧ B.card = t ∧
      shiftTripleCount A B = 18 * t - eighteenDeficit (t : ZMod 27) := by
  have hR := residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht (cubeInitialSegment 18) _ hR.1
  have hcard : (cubeInitialSegment 18).card = 18 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩

private theorem seventeen_prefix_bound {n : ℕ} (P B : Finset (Ambient n))
    (hP : P.card = 17) (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount P B + seventeenDeficit (B.card : ZMod 27) ≤ 17 * B.card := by
  have h := (result_seventeen hn hB).2 (show shiftTripleCount P B ∈ _ from
    ⟨P, B, hP, rfl, rfl⟩)
  rw [← seventeen_formula] at h
  have hle := (by decide +kernel : ∀ r : ZMod 27, seventeenDeficit r ≤ 17 * r.val)
    (B.card : ZMod 27)
  rw [ZMod.val_natCast] at hle
  have := Nat.mod_le B.card 27
  omega

private theorem span_eq_top_of_axes (D : Finset Cube)
    (h₁ : cubeFirst ∈ D) (h₂ : cubeSecond ∈ D) (h₃ : cubeThird ∈ D) :
    Submodule.span F (D : Set Cube) = ⊤ := by
  apply top_unique
  intro p _
  have hp : p.1.1 • cubeFirst + p.1.2 • cubeSecond + p.2 • cubeThird = p := by
    ext <;> simp [cubeFirst, cubeSecond, cubeThird, firstShift, secondShift]
  rw [← hp]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂)))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₃))

private theorem horizontal_cube (nine : NineHorizontal) (s : ℕ)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (D C : Finset Cube) (hD : D.card = s) (hzero : 0 ∈ D) (hneg : ∀ d ∈ D, -d ∈ D)
    (hspan : Submodule.span F (D : Set Cube) = ⊤)
    (hSeven : s = 7 → D = cubeSevenShifts) :
    shiftTripleCount D C + EighteenCertificate.horizontal s C.card ≤ s * C.card := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact seventeen_horizontal_cube 7 (by decide) D C hD hSeven
  · exact nine D C hD hzero hneg hspan
  · exact seventeen_horizontal_cube 11 (by decide) D C hD hSeven
  · exact seventeen_horizontal_cube 13 (by decide) D C hD hSeven
  · exact seventeen_horizontal_cube 15 (by decide) D C hD hSeven
  · exact seventeen_cube_upper D C hD

private theorem horizontal_fiber (nine : NineHorizontal) (seven : SevenLowRefinement)
    (eleven : ElevenRefinement) (s q : ℕ)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (D : Finset Cube) (C : Finset (Cube × F)) (hD : D.card = s)
    (hzero : 0 ∈ D) (hneg : ∀ d ∈ D, -d ∈ D)
    (hspan : Submodule.span F (D : Set Cube) = ⊤)
    (hSeven : s = 7 → D = cubeSevenShifts) (hq : q ≤ 8)
    (hcap : ∀ d ∈ D, C.card - shiftCount C (d, 0) ≤ q) :
    EighteenCertificate.tripleHorizontal s q
      (sliceOccupancy C 0) (sliceOccupancy C 1) (sliceOccupancy C 2) ≤
      s * C.card - shiftTripleCount (cubeHorizontal D) C := by
  unfold EighteenCertificate.tripleHorizontal
  split
  · rename_i hex
    rcases hex with ⟨rfl, hq', hOcc⟩ | ⟨rfl, hq', hOcc⟩ | ⟨rfl, hOcc⟩
    · simpa only [ternary_sum, sliceOccupancy] using
        seven D C q (hSeven rfl) hcap hq' hOcc
    · have hbase (a b c : Fin 28) (h : SeventeenCertificate.Exceptional a b c) :
          EighteenCertificate.horizontal 7 a.val + EighteenCertificate.horizontal 7 b.val +
            EighteenCertificate.horizontal 7 c.val = 24 := by
        rcases h with h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> decide +kernel
      rw [hbase _ _ _ hOcc, hSeven rfl]
      exact seven_exceptional_horizontal_deficit C _ _ _ rfl rfl rfl hOcc
        (fun d hd => (hcap d ((hSeven rfl).symm ▸ hd)).trans hq')
    · simpa only [ternary_sum, sliceOccupancy] using
        eleven D C q hD hzero hneg hq hcap hOcc
  · have local_bound (z : F) := horizontal_cube nine s hs D (slice C z) hD
      hzero hneg hspan hSeven
    have hCard : C.card = (slice C 0).card + (slice C 1).card + (slice C 2).card := by
      rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
      rfl
    have h₀ := local_bound 0
    have h₁ := local_bound 1
    have h₂ := local_bound 2
    simp only [cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum, hCard,
      sliceOccupancy, Nat.mul_add, Nat.add_zero]
    change _ ≤ _ - (shiftTripleCount D (slice C 0) + shiftTripleCount D (slice C 1) +
      shiftTripleCount D (slice C 2))
    omega

private abbrev shiftSpan {n : ℕ} (S : Finset (Ambient n)) :=
  Submodule.span F (S : Set (Ambient n))

private theorem span_adjoin_pair {n : ℕ} (S : Finset (Ambient n)) (p : Ambient n) :
    shiftSpan (adjoinOpposite S p) = shiftSpan S ⊔ Submodule.span F {p} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro a ha
    exact adjoin_subset_submodule _ (fun x hx => Submodule.mem_sup_left (Submodule.subset_span hx))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))) a ha
  · apply sup_le
    · exact Submodule.span_mono (subset_adjoin S p)
    · exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (by
        obtain rfl := Set.mem_singleton_iff.mp hx
        simp [adjoinOpposite])

private theorem span_rank_step {n : ℕ} (S : Finset (Ambient n)) (p : Ambient n) :
    Module.finrank F (shiftSpan (adjoinOpposite S p)) ≤ Module.finrank F (shiftSpan S) + 1 ∧
      (p ∈ shiftSpan S →
        Module.finrank F (shiftSpan (adjoinOpposite S p)) = Module.finrank F (shiftSpan S)) := by
  rw [span_adjoin_pair]
  by_cases hp : p ∈ shiftSpan S
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem p (shiftSpan S)).mpr hp)]
    exact ⟨Nat.le_succ _, fun _ => rfl⟩
  · exact ⟨(Submodule.finrank_sup_span_singleton hp).le, fun h => (hp h).elim⟩

/-- Construct the greedy prefix and retain the first step out of rank three, if it occurs. -/
private theorem greedy_prefix_with_rank {n : ℕ} (B : Finset (Ambient n)) (k : ℕ)
    (hroom : 2 * k + 1 ≤ 3 ^ n) :
    ∃ P : GreedyPrefix B k, Module.finrank F (shiftSpan P.shifts) ≤ k ∧
      (3 < Module.finrank F (shiftSpan P.shifts) →
        ∃ (j : ℕ) (Q : GreedyPrefix B j) (z : Ambient n),
          3 ≤ j ∧ j < k ∧ Q.shifts ⊆ P.shifts ∧
          Module.finrank F (shiftSpan Q.shifts) = 3 ∧ z ∉ shiftSpan Q.shifts ∧
          z ∉ Q.shifts ∧ (∀ d ∉ Q.shifts, shiftCount B d ≤ shiftCount B z)) := by
  induction k with
  | zero =>
      have hRank : Module.finrank F (shiftSpan (GreedyPrefix.start B).shifts) = 0 := by
        change Module.finrank F (Submodule.span F (({0} : Finset (Ambient n)) : Set (Ambient n))) = 0
        rw [Finset.coe_singleton, Submodule.span_singleton_eq_bot.mpr rfl]
        simp
      exact ⟨GreedyPrefix.start B, hRank.le, fun h => by omega⟩
  | succ k ih =>
      obtain ⟨P, hRank, hCross⟩ := ih (by omega)
      obtain ⟨p, R, hp, hpmax, hR⟩ := P.step (by omega)
      have hStep := span_rank_step P.shifts p
      rw [← hR] at hStep
      have hsub : P.shifts ⊆ R.shifts := hR ▸ subset_adjoin _ _
      refine ⟨R, ?_, ?_⟩
      · have := hStep.1
        omega
      · intro hRankR
        by_cases hLarge : 3 < Module.finrank F (shiftSpan P.shifts)
        · obtain ⟨j, Q, z, hj, hjk, hQR, hRankQ, hz, hzQ, hzmax⟩ := hCross hLarge
          exact ⟨j, Q, z, hj, by omega, hQR.trans hsub, hRankQ, hz, hzQ, hzmax⟩
        · have hOutside : p ∉ shiftSpan P.shifts := by
            intro hp'
            have := hStep.2 hp'
            omega
          have := hStep.1
          exact ⟨k, P, p, by omega, Nat.lt_succ_self k, hsub, by omega, hOutside, hp, hpmax⟩

private theorem span_rank_ge_three {n : ℕ} (S : Finset (Ambient n)) (hS : 9 < S.card) :
    3 ≤ Module.finrank F (shiftSpan S) := by
  classical
  let U := shiftSpan S
  let : Fintype U := Fintype.ofFinite U
  have hcard : S.card ≤ Fintype.card U := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun p : S => (⟨p.1, Submodule.subset_span p.2⟩ : U))
      (fun _ _ h => Subtype.ext (congrArg (fun x : U => x.val) h))
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card] at hcard
  by_contra! h
  change Module.finrank F U < 3 at h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show Module.finrank F U ≤ 2 by omega)
  omega

private theorem basis_of_span_rank_three {n : ℕ} (S : Finset (Ambient n))
    (hRank : Module.finrank F (shiftSpan S) = 3) :
    ∃ (u v w : Ambient n), u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ LinearIndependent F ![u, v, w] ∧
      Submodule.span F (Set.range ![u, v, w]) = shiftSpan S := by
  change Module.finrank F (Submodule.span F (S : Set (Ambient n))) = 3 at hRank
  obtain ⟨f, hmem, hspan, hLI⟩ :=
    (show ∃ f : Fin 3 → Ambient n, (∀ i, f i ∈ S) ∧
        Submodule.span F (Set.range f) = shiftSpan S ∧ LinearIndependent F f by
      have h := Submodule.exists_fun_fin_finrank_span_eq F (S : Set (Ambient n))
      rw [hRank] at h
      exact h)
  have he : ![f 0, f 1, f 2] = f := by
    funext i
    fin_cases i <;> rfl
  exact ⟨f 0, f 1, f 2, hmem 0, hmem 1, hmem 2, he.symm ▸ hLI, he.symm ▸ hspan⟩

private theorem transverse (nine : NineHorizontal) (seven : SevenLowRefinement)
    (eleven : ElevenRefinement) {n : ℕ} (S B : Finset (Ambient n))
    (hs : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17)
    (hneg : ∀ p ∈ S, -p ∈ S) (hzero : 0 ∈ S)
    (z : Ambient n) (hrank : Module.finrank F (shiftSpan S) = 3) (hz : z ∉ shiftSpan S)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hq : (B.card - shiftCount B z) + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hbad : S.card * B.card - shiftTripleCount S B + (18 - S.card) * (B.card - shiftCount B z) <
      eighteenDeficit (B.card : ZMod 27)) : False := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, hLI, hspan⟩ := basis_of_span_rank_three S hrank
  refine with_transverse_cube_fibers S B S.card rfl hneg hzero u v w z hLI
    (fun p hp => hspan.symm ▸ Submodule.subset_span hp) (hspan.symm ▸ hz) hInside ?_
  intro W _ D C a b c hD hDz hDn hDu hDv hDw ha hb hc hdir hr hSpread hSum
  have hFirst := hDu hu
  have hSecond := hDv hv
  have hThird := hDw hw
  have hSeven (h : S.card = 7) : D = cubeSevenShifts := by
    exact (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn hFirst hSecond hThird) (by rw [hD, h]; decide)).symm
  have hSpanD := span_eq_top_of_axes D hFirst hSecond hThird
  let q := B.card - shiftCount B z
  have hq8 : q ≤ 8 := by change q + 1 ≤ _ at hq; omega
  let horizontalDeficit := S.card * B.card - shiftTripleCount S B
  apply EighteenCertificate.strict_deficit_impossible univ a b c S.card q horizontalDeficit _
    hs hr ?_ hSpread hq ?_ hbad
  · dsimp only [horizontalDeficit]
    rw [← hSum]
    apply Finset.sum_le_sum
    intro i _
    have ha' : a i = sliceOccupancy (C i) 0 := Fin.ext (ha i)
    have hb' : b i = sliceOccupancy (C i) 1 := Fin.ext (hb i)
    have hc' : c i = sliceOccupancy (C i) 2 := Fin.ext (hc i)
    rw [ha', hb', hc']
    exact horizontal_fiber nine seven eleven _ q hs D (C i) hD hDz hDn hSpanD hSeven hq8 (hdir i)
  · exact horizontal_cap S B hzero q (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)

private theorem upper (nine : NineHorizontal) (seven : SevenLowRefinement)
    (eleven : ElevenRefinement) {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 18)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + eighteenDeficit (B.card : ZMod 27) ≤ 18 * B.card := by
  classical
  have hroom : 18 ≤ 3 ^ n := (show 18 ≤ 3 ^ 4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨P, _, hCross⟩ := greedy_prefix_with_rank B 8 (by omega)
  have hP : P.shifts.card = 17 := P.card_eq
  have hfull : (univ : Finset (Ambient n)).card = 3 ^ n := by simp [Ambient, ZMod.card]
  obtain ⟨z, _, hz, hzmax⟩ := choose_shift univ B P.shifts (by rw [hP, hfull]; omega)
  let T := insert z P.shifts
  have hT : T.card = 18 := by rw [Finset.card_insert_of_notMem hz, hP]
  have hPT : P.shifts ⊆ T := subset_insert _ _
  have hcompare := shiftTripleCount_le_of_threshold A T B (shiftCount B z)
    (fun p _ hp => hzmax p (mem_univ _) (fun hp' => hp (hPT hp'))) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · rfl
      · exact P.scores p hp z hz)
  rw [hA, hT] at hcompare
  apply (Nat.add_le_add_right (Nat.le_of_add_le_add_right hcompare) _).trans
  by_contra! hbad
  have hTscore : shiftTripleCount T B = shiftTripleCount P.shifts B + shiftCount B z := by
    rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hz, ← shiftTripleCount_eq_sum_shiftCount]
    exact Nat.add_comm _ _
  have h17 := seventeen_prefix_bound P.shifts B hP hn hB
  have hinc := increment (B.card : ZMod 27)
  have hzcap : B.card - shiftCount B z + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9 := by
    have := shiftCount_le_card B z
    omega
  have tail_case {j : ℕ} (Q : GreedyPrefix B j) (p : Ambient n)
      (hj : 3 ≤ j) (hj8 : j ≤ 8) (hQP : Q.shifts ⊆ P.shifts)
      (hRank : Module.finrank F (shiftSpan Q.shifts) = 3)
      (hp : p ∉ shiftSpan Q.shifts) (hpQ : p ∉ Q.shifts)
      (hpmax : ∀ d ∉ Q.shifts, shiftCount B d ≤ shiftCount B p) : False := by
    let s := Q.shifts.card
    have hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by
      have hc : s = 2 * j + 1 := Q.card_eq
      omega
    have hzQ : z ∉ Q.shifts := fun h => hz (hQP h)
    have hq := (Nat.add_le_add_right (Nat.sub_le_sub_left (hpmax z hzQ) B.card) 1).trans hzcap
    have htail := score_add_tail_bound T Q.shifts B p (hQP.trans hPT) hpmax
    rw [hT] at htail
    have hstrict : s * B.card - shiftTripleCount Q.shifts B +
        (18 - s) * (B.card - shiftCount B p) < eighteenDeficit (B.card : ZMod 27) := by
      have hsB : shiftTripleCount Q.shifts B ≤ s * B.card := score_le_mul_card _ _
      have hpB := Nat.mul_le_mul_left (18 - s) (shiftCount_le_card B p)
      have hs18 : s ≤ 18 := by have hc : s = 2 * j + 1 := Q.card_eq; omega
      have hmul : 18 * B.card = s * B.card + (18 - s) * B.card := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hs18]
      change _ ≤ _ + (18 - s) * shiftCount B p at htail
      rw [Nat.mul_sub_left_distrib]
      omega
    exact transverse nine seven eleven Q.shifts B hs Q.neg_mem Q.zero_mem p hRank hp
      (fun d hd => Q.scores d hd p hpQ) hq hstrict
  by_cases hLarge : 3 < Module.finrank F (shiftSpan P.shifts)
  · obtain ⟨j, Q, p, hj, hj8, hQP, hRank, hp, hpQ, hpmax⟩ := hCross hLarge
    exact tail_case Q p hj hj8.le hQP hRank hp hpQ hpmax
  · have hRank : Module.finrank F (shiftSpan P.shifts) = 3 := by
      have := span_rank_ge_three P.shifts (by omega)
      omega
    by_cases hzSpan : z ∈ shiftSpan P.shifts
    · obtain ⟨u, v, w, _, _, _, hLI, hspan⟩ := basis_of_span_rank_three P.shifts hRank
      have hInside : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![u, v, w]) := by
        intro p hp
        rw [hspan]
        rcases mem_insert.mp hp with rfl | hp
        · exact hzSpan
        · exact Submodule.subset_span hp
      exact (not_lt_of_ge (cube_span_upper T B hT u v w hLI hInside
        eighteenDeficit (by decide) subadditive cube_upper)) hbad
    · exact tail_case P z (by decide) le_rfl (Subset.refl _) hRank hzSpan hz
        (fun d hd => hzmax d (mem_univ _) hd)

end Eighteen

open Eighteen

/-- Exact ordered additive-triple maximum for eighteen shifts at every residue modulo 27. -/
theorem result_eighteen (nine : NineHorizontal) (seven : SevenLowRefinement)
    (eleven : ElevenRefinement) {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 18 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (18 * (t - t % 27) + (t % 27) ^ 2 -
        9 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [← Eighteen.formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := Eighteen.attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := Eighteen.upper nine seven eleven A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
