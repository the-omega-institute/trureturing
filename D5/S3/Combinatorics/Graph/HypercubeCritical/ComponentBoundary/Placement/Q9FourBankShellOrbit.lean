/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FourBankShellOrbit
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-point shell bank closes into at least six slots. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance

/-! The two-flip action on the distance-four shell of a five-axis fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourBankShellOrbit

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open Q9InactiveContactFibre (restrictToFibre sameFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private differingAxes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private two_flip_involutive orbit_closure_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance

open Classical in
/-- At most two shell points have their two-flip partners in the bank. A bank
of at least four points therefore occupies at least six slots after closure. -/
theorem two_flip_distance_four_closure_card_ge_six
    (A : Finset (Fin 9)) (hA : A.card = 5) (z : Q 9) (V : Finset (Q 9))
    {j k : Fin 9} (hj : j ∈ A) (hk : k ∈ A) (hjk : j ≠ k)
    (hshell : ∀ x ∈ V, sameFibre A z x ∧ hammingDist z x = 4) (hV : 4 ≤ V.card) :
    6 ≤ (V ∪ V.image (fun x : Q 9 => flip (flip x j) k)).card := by
  let σ (x : Q 9) := flip (flip x j) k
  let I := V ∩ V.image σ
  let agrees (x : Q 9) := A.filter (fun l => z l = x l)
  have hinv : Function.Involutive σ := two_flip_involutive j k
  have hone (x : Q 9) (hx : x ∈ V) : (agrees x).card = 1 := by
    obtain ⟨hf, hd⟩ := hshell x hx
    have hdiff : A.filter (fun l => z l ≠ x l) = differingAxes z x := by
      ext l
      simp only [differingAxes, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => by_contra fun hl => h (hf l hl).symm
    have hsum := card_filter_add_card_filter_not (s := A) (fun l => z l = x l)
    rw [hdiff, show (differingAxes z x).card = 4 from hd, hA] at hsum
    change (agrees x).card + 4 = 5 at hsum
    omega
  let slots : Finset (Finset (Fin 9)) := {{j}, {k}}
  have hslots : Set.MapsTo agrees (I : Set (Q 9)) (slots : Set (Finset (Fin 9))) := by
    intro x hx
    change x ∈ I at hx
    change agrees x ∈ slots
    obtain ⟨hxV, hxImage⟩ := mem_inter.mp hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hxImage
    have hpartner : σ x ∈ V := by
      rw [← hyx, hinv y]
      exact hy
    obtain ⟨a, ha⟩ := card_eq_one.mp (hone x hxV)
    by_cases haj : a = j
    · simp [slots, ha, haj]
    by_cases hak : a = k
    · simp [slots, ha, hak]
    exfalso
    have hne (l : Fin 9) (hl : l ∈ A) (hal : a ≠ l) : z l ≠ x l := by
      intro heq
      have hm : l ∈ agrees x := mem_filter.mpr ⟨hl, heq⟩
      rw [ha] at hm
      exact hal (mem_singleton.mp hm).symm
    have hja : j ∈ agrees (σ x) := mem_filter.mpr ⟨hj, by
      change z j = Function.update (flip x j) k (!(flip x j k)) j
      rw [Function.update_of_ne hjk, BalancedCriticalSpectrum.flip_apply_same]
      exact Bool.eq_not_of_ne (hne j hj haj)⟩
    have hka : k ∈ agrees (σ x) := mem_filter.mpr ⟨hk, by
      change z k = flip (flip x j) k k
      rw [BalancedCriticalSpectrum.flip_apply_same]
      change z k = !(Function.update x j (!x j) k)
      rw [Function.update_of_ne hjk.symm]
      exact Bool.eq_not_of_ne (hne k hk hak)⟩
    have htwo := card_le_card (insert_subset hja (singleton_subset_iff.mpr hka))
    rw [card_pair hjk, hone (σ x) hpartner] at htwo
    omega
  have hagrees : Set.InjOn agrees (I : Set (Q 9)) := by
    intro x hx y hy he
    change x ∈ I at hx
    change y ∈ I at hy
    funext l
    by_cases hl : l ∈ A
    · have hm : l ∈ agrees x ↔ l ∈ agrees y := by rw [he]
      have h : z l = x l ↔ z l = y l := by simpa [agrees, hl] using hm
      cases hz : z l <;> cases hx' : x l <;> cases hy' : y l <;>
        simp [hz, hx', hy'] at h ⊢
    · exact ((hshell x (mem_inter.mp hx).1).1 l hl).trans
        ((hshell y (mem_inter.mp hy).1).1 l hl).symm
  have hdistinct : ({j} : Finset (Fin 9)) ≠ {k} := fun h => hjk (singleton_injective h)
  have hinter : I.card ≤ 2 := (card_le_card_of_injOn agrees hslots hagrees).trans_eq
    (card_pair hdistinct)
  have hsum := card_union_add_card_inter V (V.image σ)
  rw [card_image_of_injective V hinv.injective] at hsum
  change (V ∩ V.image σ).card ≤ 2 at hinter
  change 6 ≤ (V ∪ V.image σ).card
  omega

open Classical in
/-- A neighbouring four-point `D` bank in a mixed fibre caps the `C` bank
at ten chosen points. In a pure `C` fibre this caps the entire chosen bank. -/
theorem adjacent_fibre_bank_le_ten_of_four_mixed {C D : Finset (Q 9)}
    (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9) {i j k : Fin 9}
    (hi : i ∉ univ.map e) (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    let R := (restrictToFibre D A (flip z i)).filter (fun x => parity x = b)
    ((restrictToFibre C A (flip z i)).filter (fun x => parity x = b)).Nonempty →
    4 ≤ R.card → L.card ≤ 10 := by
  intro A L R hMixed hR
  obtain ⟨x, hx⟩ := hMixed
  obtain ⟨hxF, hxb⟩ := mem_filter.mp hx
  obtain ⟨hxC, hxf⟩ := mem_filter.mp hxF
  have hA : A.card = 5 := by simp [A]
  have hshell (y : Q 9) (hy : y ∈ R) : sameFibre A x y ∧ hammingDist x y = 4 := by
    obtain ⟨hyF, hyb⟩ := mem_filter.mp hy
    obtain ⟨hyD, hyf⟩ := mem_filter.mp hyF
    refine ⟨fun l hl => (hyf l hl).trans (hxf l hl).symm, ?_⟩
    exact five_axis_cross_distance b (flip z i) A hA hsep hinside hxC hyD hxb hyb hxf hyf
  let σ (x : Q 9) := flip (flip x j) k
  have hclose : 6 ≤ (R ∪ R.image σ).card :=
    two_flip_distance_four_closure_card_ge_six A hA x R hj hk hjk hshell hR
  rw [show (R ∪ R.image σ).card = R.card + (R \ R.image σ).card from
    orbit_closure_card R j k] at hclose
  have hpack := (Q9PurePairInvariance.adjacent_fibre_orbit_packing b z e hi hj hk hmj hmk).2.2.2.2
  change L.card + R.card + (L \ L.image σ).card + (R \ R.image σ).card ≤ 16 at hpack
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourBankShellOrbit
