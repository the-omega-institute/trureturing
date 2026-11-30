/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureAmbient
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient cube actions normalize inactive axes and lift transverse actions with parity compensation. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseActionGeometry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangBalancedSymmetry

/-! Ambient cube actions normalize inactive axes and lift transverse actions with parity compensation. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureAmbient

open Finset
open scoped BigOperators Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9ChosenBankTransport (transverse chosenSupport lift)
open Q9TransverseActionGeometry (extend extendAxes extend_flip extendAxes_free
  extendAxes_transverse extend_lift)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements parity_normalize)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open private normalize_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private parity_normalize_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
open private parity_flip foldl_flip_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

/-- The geometric premises of the fourteen-pure case, with the inactive axes ordered. -/
structure Geometry (C D : Finset (Q 9)) (A : Finset (Fin 9)) (g : Fin 4 ↪ Fin 9)
    (b : Bool) (j₀ j₁ : Fin 9) : Prop where
  cover : ∀ j, j ∉ A ↔ ∃ i, g i = j
  first_mem : j₀ ∈ A
  second_mem : j₁ ∈ A
  distinct : j₀ ≠ j₁
  regular_left : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3
  regular_right : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3
  balanced_left : IsBalanced C
  balanced_right : IsBalanced D
  separated : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y
  large_left : 66 ≤ C.card
  large_right : 66 ≤ D.card
  total : C.card + D.card = 258
  pure : (pureWords C D b g).card = 14
  no_inside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ A
  inactive : ∀ i : Fin 4,
    ({j₀, g i} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
    ({j₁, g i} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2

/-- The free axes used by the fourteen-pure case statements. -/
abbrev standardFreeAxes : Finset (Fin 9) := {0, 1, 2, 3, 4}

private theorem standardFreeAxes_eq : standardFreeAxes = univ.map (Fin.castAddEmb 4) := by
  decide +kernel

private theorem exists_free_order {u v : Fin 5} (hne : u ≠ v) :
    ∃ τ : Equiv.Perm (Fin 5), τ 0 = u ∧ τ 1 = v := by
  let ρ := Equiv.swap (0 : Fin 5) u
  have hρ : ρ 0 = u := Equiv.swap_apply_left _ _
  have hneq : u ≠ ρ 1 := by
    rw [← hρ]
    exact fun h => (by decide : (0 : Fin 5) ≠ 1) (ρ.injective h)
  refine ⟨ρ.trans (Equiv.swap (ρ 1) v), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (ρ 1) v (ρ 0) = u
  rw [hρ, Equiv.swap_apply_of_ne_of_ne hneq hne]

open Classical in
private theorem exists_axis_permutation (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    {j₀ j₁ : Fin 9} (h₀ : j₀ ∈ univ.map e) (h₁ : j₁ ∈ univ.map e) (hne : j₀ ≠ j₁) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = j₀ ∧ σ 1 = j₁ ∧
      (∀ i, σ i ∈ univ.map e ↔ i ∈ standardFreeAxes) ∧
      ∀ i, σ (transverse i) = g i := by
  obtain ⟨u, _, rfl⟩ := mem_map.mp h₀
  obtain ⟨v, _, rfl⟩ := mem_map.mp h₁
  obtain ⟨τ, hτ₀, hτ₁⟩ := exists_free_order (fun h => hne (congrArg e h))
  have hdisjoint (a : Fin 5) (i : Fin 4) : e a ≠ g i := by
    intro heq
    exact (hcover (g i)).mpr ⟨i, rfl⟩ (mem_map.mpr ⟨a, mem_univ _, heq⟩)
  let f : Fin 5 ⊕ Fin 4 → Fin 9 := Sum.elim (fun a => e (τ a)) g
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (τ.injective (e.injective hab))
    · exact (hdisjoint _ _ hab).elim
    · exact (hdisjoint _ _ hab.symm).elim
    · exact congrArg Sum.inr (g.injective hab)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  let σ : Equiv.Perm (Fin 9) := finSumFinEquiv.symm.trans (Equiv.ofBijective f hbij)
  have hfree (i : Fin 5) : σ (i.castAdd 4) = e (τ i) := by
    change f (finSumFinEquiv.symm (i.castAdd 4)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have htrans (i : Fin 4) : σ (transverse i) = g i := by
    change f (finSumFinEquiv.symm (Fin.natAdd 5 i)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  refine ⟨σ, (hfree 0).trans (congrArg e hτ₀), (hfree 1).trans (congrArg e hτ₁),
    fun i => ⟨?_, ?_⟩, htrans⟩
  · intro hi
    obtain ⟨k, _, hk⟩ := mem_map.mp hi
    rw [standardFreeAxes_eq]
    exact mem_map.mpr ⟨τ.symm k, mem_univ _, σ.injective (by
      rw [Fin.castAddEmb_apply, hfree, τ.apply_symm_apply, hk])⟩
  · rw [standardFreeAxes_eq]
    rintro hi
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    exact mem_map.mpr ⟨τ k, mem_univ _, (hfree k).symm⟩

private theorem parity_origin : parity origin = false := by
  change (∑ _ : Fin 9, (0 : Bool)) = 0
  simp

open Classical in
private theorem normalize_regular_balanced {C : Finset (Q 9)} (σ : Equiv.Perm (Fin 9))
    (o : Q 9) (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    ((hypercube 9).induce ((C.map (normalize σ o).toEmbedding : Finset (Q 9)) :
      Set (Q 9))).IsRegularOfDegree 3 ∧ IsBalanced (C.map (normalize σ o).toEmbedding) := by
  have hflip (x : Q 9) (i : Fin 9) :
      normalize σ o (flip x i) = flip (normalize σ o x) (σ.symm i) := by
    simpa only [Equiv.symm_symm] using normalize_flip σ.symm o x i
  rw [map_eq_image]
  exact HuangBalancedSymmetry.cube_action_regular_balanced (normalize σ o) σ.symm hflip hr hb

private theorem normalize_bank (σ : Equiv.Perm (Fin 9)) (o : Q 9)
    {g g' : Fin 4 ↪ Fin 9} (W : Q 4 ≃ Q 4)
    (hproj : ∀ x : Q 9, normalize σ o x ∘ g' = W (x ∘ g))
    (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    bank (C.map (normalize σ o).toEmbedding) g' (b + parity o) (W p) =
      (bank C g b p).map (normalize σ o).toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := (normalize σ o).surjective y
  simp only [mem_bank, mem_map_equiv, Equiv.symm_apply_apply, parity_normalize_eq,
    hproj, W.injective.eq_iff]

open Classical in
private theorem normalize_pureWords (σ : Equiv.Perm (Fin 9)) (o : Q 9)
    {g g' : Fin 4 ↪ Fin 9} (W : Q 4 ≃ Q 4)
    (hproj : ∀ x : Q 9, normalize σ o x ∘ g' = W (x ∘ g))
    (C D : Finset (Q 9)) (b : Bool) :
    pureWords (C.map (normalize σ o).toEmbedding) (D.map (normalize σ o).toEmbedding)
        (b + parity o) g' = (pureWords C D b g).map W.toEmbedding := by
  ext q
  obtain ⟨p, rfl⟩ := W.surjective q
  simp only [pureWords, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_apply_apply,
    normalize_bank σ o W hproj, map_nonempty, map_eq_empty]

open Classical in
private theorem Geometry.transport {C D : Finset (Q 9)} {A A' : Finset (Fin 9)}
    {g g' : Fin 4 ↪ Fin 9} {b : Bool} {j₀ j₁ k₀ k₁ : Fin 9}
    (h : Geometry C D A g b j₀ j₁)
    (σ : Equiv.Perm (Fin 9)) (o : Q 9) (π : Equiv.Perm (Fin 4)) (W : Q 4 ≃ Q 4)
    (hfree : ∀ i, σ i ∈ A ↔ i ∈ A')
    (htrans : ∀ i, σ (g' i) = g (π i))
    (h₀ : σ k₀ = j₀) (h₁ : σ k₁ = j₁)
    (hproj : ∀ x : Q 9, normalize σ o x ∘ g' = W (x ∘ g)) :
    Geometry (C.map (normalize σ o).toEmbedding) (D.map (normalize σ o).toEmbedding)
      A' g' (b + parity o) k₀ k₁ := by
  obtain ⟨hrC, hbC⟩ := normalize_regular_balanced σ o h.regular_left h.balanced_left
  obtain ⟨hrD, hbD⟩ := normalize_regular_balanced σ o h.regular_right h.balanced_right
  have hmap (T : Finset (Fin 9)) : T.map σ.toEmbedding ∈ minimumDisplacements C D b 2 ↔
      T ∈ minimumDisplacements (C.map (normalize σ o).toEmbedding)
        (D.map (normalize σ o).toEmbedding) (b + parity o) 2 := by
    simp only [normalize_minimumDisplacements, ← Equiv.finsetCongr_toEmbedding, mem_map_equiv,
      Equiv.finsetCongr_symm, Equiv.symm_symm, Equiv.finsetCongr_apply]
  refine {
    cover := fun j => ?_
    first_mem := (hfree _).mp (h₀.symm ▸ h.first_mem)
    second_mem := (hfree _).mp (h₁.symm ▸ h.second_mem)
    distinct := fun he => h.distinct (h₀.symm.trans ((congrArg σ he).trans h₁))
    regular_left := hrC
    regular_right := hrD
    balanced_left := hbC
    balanced_right := hbD
    separated := ?_
    large_left := by simpa only [card_map] using h.large_left
    large_right := by simpa only [card_map] using h.large_right
    total := by simpa only [card_map] using h.total
    pure := by rw [normalize_pureWords σ o W hproj, card_map, h.pure]
    no_inside := ?_
    inactive := ?_
  }
  · rw [← hfree, h.cover]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨π.symm i, σ.injective (by rw [htrans, π.apply_symm_apply, hi])⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π i, (htrans i).symm⟩
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    change 2 ≤ hammingDist (normalize σ o u) (normalize σ o v)
    rw [normalize_hammingDist]
    exact h.separated u hu v hv
  · intro T hT hsub
    apply h.no_inside _ ((hmap T).mpr hT)
    rintro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (hfree j).mpr (hsub hj)
  · intro i
    rcases h.inactive (π i) with ⟨hmiss₀, hmiss₁⟩
    constructor
    · intro hm
      apply hmiss₀
      simpa [h₀, htrans] using (hmap {k₀, g' i}).mpr hm
    · intro hm
      apply hmiss₁
      simpa [h₁, htrans] using (hmap {k₁, g' i}).mpr hm

/-- Send the complementary axes to standard position and the selected parity to
false. The translation uses only the first inactive axis, so each bank keeps
its original transverse word. -/
theorem exists_normalized {C D : Finset (Q 9)} {e : Fin 5 ↪ Fin 9} {g : Fin 4 ↪ Fin 9}
    {b : Bool} {j₀ j₁ : Fin 9} (h : Geometry C D (univ.map e) g b j₀ j₁) :
    ∃ (σ : Equiv.Perm (Fin 9)) (o : Q 9),
      let E := normalize σ o
      σ 0 = j₀ ∧ σ 1 = j₁ ∧ (∀ i, σ i ∈ univ.map e ↔ i ∈ standardFreeAxes) ∧
      (∀ i, σ (transverse i) = g i) ∧
      (∀ x, parity (E x) = false ↔ parity x = b) ∧
      (∀ x : Q 9, E x ∘ transverse = x ∘ g) ∧
      Geometry (C.map E.toEmbedding) (D.map E.toEmbedding)
        standardFreeAxes transverse false 0 1 := by
  obtain ⟨σ, h₀, h₁, hfree, htrans⟩ :=
    exists_axis_permutation e g h.cover h.first_mem h.second_mem h.distinct
  let o := if b then flip origin j₀ else origin
  have ho : parity o = b := by
    cases b <;> simp [o, parity_flip, parity_origin]
  have hshift : b + parity o = false := by
    rw [ho]
    cases b <;> rfl
  have hproj (x : Q 9) : normalize σ o x ∘ transverse = x ∘ g := by
    funext i
    have hne : g i ≠ j₀ := fun he =>
      (h.cover (g i)).mpr ⟨i, rfl⟩ (he.symm ▸ h.first_mem)
    have hoi : o (g i) = false := by
      cases b <;> simp [o, origin, BalancedCriticalSpectrum.flip, hne]
    change (x (σ (transverse i)) != o (σ (transverse i))) = x (g i)
    rw [htrans, hoi]
    cases x (g i) <;> rfl
  refine ⟨σ, o, h₀, h₁, hfree, htrans, fun x => ?_, hproj, ?_⟩
  · rw [← hshift]
    exact parity_normalize_eq σ o x b
  · rw [← hshift]
    exact h.transport σ o (Equiv.refl _) (Equiv.refl _) hfree htrans h₀ h₁ hproj

private theorem normalize_chosenSupport (σ : Equiv.Perm (Fin 9)) (o : Q 9)
    (W : Q 4 ≃ Q 4)
    (hproj : ∀ x : Q 9, normalize σ o x ∘ transverse = W (x ∘ transverse))
    (C : Finset (Q 9)) (b : Bool) :
    chosenSupport (C.map (normalize σ o).toEmbedding) (b + parity o) =
      (chosenSupport C b).map W.toEmbedding := by
  ext q
  obtain ⟨p, rfl⟩ := W.surjective q
  simp only [chosenSupport, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_apply_apply,
    normalize_bank σ o W hproj, map_nonempty]

private theorem extend_eq_normalize (W : Q 4 ≃ Q 4) (π : Equiv.Perm (Fin 4))
    (hW : ∀ p i, W (flip p i) = flip (W p) (π i)) (x : Q 9) :
    extend W x = normalize (extendAxes π).symm (extend W origin ∘ extendAxes π) x := by
  let E := normalize (extendAxes π).symm (extend W origin ∘ extendAxes π)
  have hzero : extend W origin = E origin := by
    funext i
    change extend W origin i = (false != extend W origin (extendAxes π ((extendAxes π).symm i)))
    rw [Equiv.apply_symm_apply]
    cases extend W origin i <;> rfl
  have hword (word : List (Fin 9)) (y : Q 9) (hy : extend W y = E y) :
      extend W (word.foldl flip y) = E (word.foldl flip y) := by
    induction word generalizing y with
    | nil => exact hy
    | cons i word ih =>
        rw [List.foldl_cons]
        apply ih
        rw [extend_flip hW, hy]
        exact (normalize_flip (extendAxes π) (extend W origin ∘ extendAxes π) y i).symm
  let axes := univ.filter (fun i => x i = true)
  have hx : axes.toList.foldl flip origin = x := by
    funext i
    rw [foldl_flip_apply _ (nodup_toList _) origin i]
    cases hi : x i <;> simp [axes, origin, hi]
  change extend W x = E x
  rw [← hx]
  exact hword _ _ hzero

/-- Lift a transverse affine action, including the flip-equivariant actions
returned by pair normalization. If its translation is odd, toggle the first
inactive free bit as well. The selected parity and both inactive axes are
preserved, and the chosen supports and pure words are mapped by the action. -/
theorem exists_transverse_transport {C D : Finset (Q 9)} {W : Q 4 ≃ Q 4}
    {π : Equiv.Perm (Fin 4)}
    (h : Geometry C D standardFreeAxes transverse false 0 1)
    (hW : ∀ p i, W (flip p i) = flip (W p) (π i)) :
    ∃ o : Q 9,
      let E := normalize (extendAxes π).symm o
      (∀ x, parity (E x) = parity x) ∧
      (∀ x : Q 9, E x ∘ transverse = W (x ∘ transverse)) ∧
      chosenSupport (C.map E.toEmbedding) false = (chosenSupport C false).map W.toEmbedding ∧
      chosenSupport (D.map E.toEmbedding) false = (chosenSupport D false).map W.toEmbedding ∧
      pureWords (C.map E.toEmbedding) (D.map E.toEmbedding) false transverse =
        (pureWords C D false transverse).map W.toEmbedding ∧
      Geometry (C.map E.toEmbedding) (D.map E.toEmbedding)
        standardFreeAxes transverse false 0 1 := by
  let σ := (extendAxes π).symm
  let o₀ := extend W origin ∘ extendAxes π
  let o := if parity o₀ then flip o₀ 0 else o₀
  have ho : parity o = false := by
    cases hp : parity o₀ <;> simp [o, hp, parity_flip]
  have hshift : false + parity o = false := by rw [ho]; rfl
  have hfix (i : Fin 5) : σ (i.castAdd 4) = i.castAdd 4 := by
    apply (extendAxes π).injective
    change extendAxes π ((extendAxes π).symm (i.castAdd 4)) = extendAxes π (i.castAdd 4)
    rw [Equiv.apply_symm_apply, extendAxes_free]
  have hfree (i : Fin 9) : σ i ∈ standardFreeAxes ↔ i ∈ standardFreeAxes := by
    rw [standardFreeAxes_eq]
    constructor
    · intro hi
      obtain ⟨k, hk, he⟩ := mem_map.mp hi
      exact mem_map.mpr ⟨k, hk, σ.injective ((hfix k).trans he)⟩
    · intro hi
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
      exact mem_map.mpr ⟨k, hk, (hfix k).symm⟩
  have htrans (i : Fin 4) : σ (transverse i) = transverse (π.symm i) := by
    apply (extendAxes π).injective
    change extendAxes π ((extendAxes π).symm (transverse i)) =
      extendAxes π (transverse (π.symm i))
    rw [Equiv.apply_symm_apply, extendAxes_transverse, π.apply_symm_apply]
  have hproj (x : Q 9) : normalize σ o x ∘ transverse = W (x ∘ transverse) := by
    calc
      normalize σ o x ∘ transverse = normalize σ o₀ x ∘ transverse := by
        funext i
        have hne : σ (transverse i) ≠ 0 := by
          rw [htrans]
          intro he
          have hv : 5 + (π.symm i).val = 0 := congrArg Fin.val he
          omega
        have hsame : o (σ (transverse i)) = o₀ (σ (transverse i)) := by
          cases hp : parity o₀ <;> simp [o, hp, BalancedCriticalSpectrum.flip, hne]
        change (x (σ (transverse i)) != o (σ (transverse i))) =
          (x (σ (transverse i)) != o₀ (σ (transverse i)))
        rw [hsame]
      _ = extend W x ∘ transverse := by rw [extend_eq_normalize W π hW x]
      _ = W (x ∘ transverse) := by
        obtain ⟨⟨u, p⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) 5 4).surjective x
        change extend W (lift u p) ∘ transverse = W (lift u p ∘ transverse)
        simp only [extend_lift, lift_transverse]
  refine ⟨o, fun x => ?_, hproj, ?_, ?_, ?_, ?_⟩
  · rw [parity_normalize, ho]
    cases parity x <;> rfl
  · simpa only [hshift] using normalize_chosenSupport σ o W hproj C false
  · simpa only [hshift] using normalize_chosenSupport σ o W hproj D false
  · simpa only [hshift] using normalize_pureWords σ o W hproj C D false
  · have h₀ : σ (0 : Fin 9) = 0 := hfix 0
    have h₁ : σ (1 : Fin 9) = 1 := hfix 1
    simpa only [hshift] using h.transport σ o π.symm W hfree htrans h₀ h₁ hproj

#print axioms exists_normalized
#print axioms exists_transverse_transport

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureAmbient
