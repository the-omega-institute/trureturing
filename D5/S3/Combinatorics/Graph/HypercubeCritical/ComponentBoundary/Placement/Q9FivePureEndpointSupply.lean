/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FivePureEndpointSupply
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: The endpoint parity banks bound edge supply to pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBankLift

/-! Pointwise incidence bounds for endpoints feeding the pure banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FivePureEndpointSupply

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank transverseDegree)
open private flip_same_fibre five_axis_cross_distance mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private sum_card_filter_comm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence

set_option maxHeartbeats 4000000 in
open Classical in
/-- Exposed pure fibres supply at most six incidences per hole, less six.
A full mixed fibre supplies at most seven incidences. A deficient mixed
fibre with fifteen free edges supplies at most thirty-three. -/
theorem incidence_bounds {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3) :
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => (fun i => x (g i)) = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (BalancedCriticalSpectrum.flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let holes (p : Q 4) := 16 - occ p
    let U := C ∪ D
    let L := (U.filter (fun x => parity x = b)).filter (fun x => (fun i => x (g i)) ∈ P)
    let R (S : Finset (Q 9)) (p : Q 4) := parityBank S A (lift p) (!b)
    let count (S : Finset (Q 9)) (p : Q 4) := ∑ y ∈ R S p, (directions L y).card
    largeExposure = ∅ →
    (∀ p ∈ P, bank D p = ∅ → ∀ i : Fin 4, flip p i ∈ P → bank D (flip p i) = ∅) →
    (∀ p ∈ P, bank C p = ∅ → ∀ i : Fin 4, flip p i ∈ P → bank C (flip p i) = ∅) →
    (∀ p ∈ P, edges p + 6 ≤ 5 * holes p) →
    (∀ p ∈ M, edges p ≤ 15) →
    (∀ p ∈ M, occ p ≠ 6 → occ p < 6 ∧ edges p = 15) →
    (∀ p ∈ P, count U p + 6 ≤ 6 * holes p) ∧
      (∀ p ∈ M, count U p ≤ 7 + 26 * (6 - occ p)) := by
  intro bank M P largeExposure A occ edges holes U L R count
  intro hno hpureC hpureD hboundary hmedgeOne hdefective
  let project (x : Q 9) : Q 4 := fun i => x (g i)
  have hA : A.card = 5 := by simp [A]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have hdis : Disjoint P M := disjoint_left.mpr (by
    intro p hp hm
    have hm' := (mem_filter.mp hm).2
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · exact hm'.2.ne_empty hp'.2
    · exact hm'.1.ne_empty hp'.1)
  have hCD : Disjoint C D := disjoint_left.mpr (fun x hx hy => by
    have h := hsep x hx x hy
    simp at h)
  have hnCD (x : Q 9) (i : Fin 9) (hx : x ∈ C) : BalancedCriticalSpectrum.flip x i ∉ D := by
    intro hy
    have h := hsep x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hnDC (x : Q 9) (i : Fin 9) (hx : x ∈ D) : BalancedCriticalSpectrum.flip x i ∉ C := by
    intro hy
    have h := hsep _ hy x hx
    rw [hammingDist_comm, BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hbankUnion (q : Q 4) : bank U q = bank C q ∪ bank D q := by
    ext x
    simp only [U, bank, mem_filter, mem_union]
    tauto
  have hdir (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hx | hx
    · have he : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hnCD x i hx)
      rw [he]
      exact regular_directions C hrC hx
    · have he : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hnDC x i hx)
      rw [he]
      exact regular_directions D hrD hx

  have hmemL {x : Q 9} : x ∈ L ↔ x ∈ U ∧ parity x = b ∧ project x ∈ P := by
    simp only [L, project, mem_filter, and_assoc]
  have hmemBank {S : Finset (Q 9)} {x : Q 9} {p : Q 4} :
      x ∈ bank S p ↔ x ∈ S ∧ parity x = b ∧ project x = p := by
    simp only [bank, project, mem_filter, and_assoc]
  have hmemLift {S : Finset (Q 9)} {y : Q 9} {p : Q 4} {c : Bool} :
      y ∈ parityBank S A (lift p) c ↔ y ∈ S ∧ parity y = c ∧ project y = p := by
    have hF : sameFibre A (lift p) y ↔ project y = p := by
      constructor
      · intro h
        have he : project y = project (lift p) := funext fun i => h (g i) (hout i)
        exact he.trans (hproj p)
      · intro h a ha
        obtain ⟨i, rfl⟩ := (hcover a).mp ha
        exact congrFun (h.trans (hproj p).symm) i
    simp only [mem_parityBank, hF]
    tauto
  have hrepr (S : Finset (Q 9)) (p : Q 4) :
      bank S p = (restrictToFibre S A (lift p)).filter (fun y => parity y = b) := by
    ext y
    change y ∈ bank S p ↔ y ∈ parityBank S A (lift p) b
    exact (hmemBank (S := S) (x := y) (p := p)).trans
      (hmemLift (S := S) (y := y) (p := p) (c := b)).symm
  have hmemR {S : Finset (Q 9)} {y : Q 9} {p : Q 4} :
      y ∈ R S p ↔ y ∈ S ∧ parity y = !b ∧ project y = p :=
    hmemLift (c := !b)
  have hfreeProj (y : Q 9) {a : Fin 9} (ha : a ∈ A) :
      project (BalancedCriticalSpectrum.flip y a) = project y :=
    funext fun i => flip_same_fibre (z := y) ha (g i) (hout i)
  have htransProj (y : Q 9) (i : Fin 4) :
      project (BalancedCriticalSpectrum.flip y (g i)) = BalancedCriticalSpectrum.flip (project y) i := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [project]
    · simp [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl]

  -- An endpoint in the other component cannot reach a pure bank.
  have hcount_eq (S T : Finset (Q 9)) (p : Q 4) (hST : U = S ∪ T)
      (hoff : ∀ y ∈ T, ∀ a : Fin 9, flip y a ∉ S)
      (hat : p ∈ P → bank T p = ∅)
      (hadj : ∀ i : Fin 4, flip p i ∈ P → bank T (flip p i) = ∅) :
      count U p = count S p := by
    symm
    apply sum_subset
    · intro y hy
      obtain ⟨hyS, hyb, hyp⟩ := hmemR.mp hy
      have hyU : y ∈ U := by
        rw [hST]
        exact mem_union_left T hyS
      exact hmemR.mpr ⟨hyU, hyb, hyp⟩
    · intro y hy hyS
      obtain ⟨hyU, hyb, hyp⟩ := hmemR.mp hy
      have hyST : y ∈ S ∪ T := by rwa [← hST]
      have hyT := (mem_union.mp hyST).resolve_left
        (fun hs => hyS (hmemR.mpr ⟨hs, hyb, hyp⟩))
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hxU, hxb, hxP⟩ := hmemL.mp ((mem_directions L y a).mp ha)
      have hxST : BalancedCriticalSpectrum.flip y a ∈ S ∪ T := by rwa [← hST]
      have hxT := (mem_union.mp hxST).resolve_left (hoff y hyT a)
      by_cases haA : a ∈ A
      · have hproj' := (hfreeProj y haA).trans hyp
        have hx := hmemBank.mpr ⟨hxT, hxb, hproj'⟩
        rw [hat (hproj' ▸ hxP)] at hx
        exact notMem_empty _ hx
      · obtain ⟨i, rfl⟩ := (hcover a).mp haA
        have hproj' : project (flip y (g i)) = flip p i := by rw [htransProj, hyp]
        have hx := hmemBank.mpr ⟨hxT, hxb, hproj'⟩
        rw [hadj i (hproj' ▸ hxP)] at hx
        exact notMem_empty _ hx
  have hcount_le (S : Finset (Q 9)) (p : Q 4) (hS : S ⊆ U) :
      count S p ≤ 3 * (R S p).card := by
    calc
      _ ≤ ∑ _y ∈ R S p, (3 : ℕ) := by
        apply sum_le_sum
        intro y hy
        have hsub : directions L y ⊆ directions U y := by
          intro a ha
          exact (mem_directions U y a).mpr
            (hmemL.mp ((mem_directions L y a).mp ha)).1
        exact (card_le_card hsub).trans_eq (hdir y (hS (hmemR.mp hy).1))
      _ = _ := by simp [Nat.mul_comm]
  have hholesBank (S : Finset (Q 9)) (p : Q 4) :
      ((parityBank univ A (lift p) b).filter (fun x => x ∉ S)).card =
        16 - (bank S p).card := by
    have hoccupied : (parityBank univ A (lift p) b).filter (fun x => x ∈ S) = bank S p := by
      ext x
      simp only [mem_filter, hmemLift, hmemBank, mem_univ, true_and]
      tauto
    have hcard : (parityBank univ A (lift p) b).card = 16 :=
      five_axis_parity_fibre_card e (lift p) b
    have hsum := card_filter_add_card_filter_not (s := parityBank univ A (lift p) b)
      (fun x => x ∈ S)
    rw [hoccupied, hcard] at hsum
    omega

  -- Every exposed pure fibre spends at most six incidences per hole, less six.
  have hpureCount (S : Finset (Q 9)) (p : Q 4) (hp : p ∈ P) (hS : S ⊆ U)
      (hocc : (bank S p).card = occ p)
      (hedge : (freeEdges S (bank S p) A).card = edges p) :
      count S p ≤ 6 * holes p - 6 := by
    have h := Q9FibreTransverseDegree.five_mul_opposite_card_le S A hA (lift p) b
    change 5 * (R S p).card ≤ (freeEdges S (parityBank S A (lift p) b) A).card +
      5 * ((parityBank univ A (lift p) b).filter (fun x => x ∉ S)).card at h
    rw [show parityBank S A (lift p) b = bank S p from (hrepr S p).symm,
      hholesBank, hedge, hocc] at h
    change 5 * (R S p).card ≤ edges p + 5 * holes p at h
    have hb := hboundary p hp
    have ht : (R S p).card ≤ 2 * holes p - 2 := by omega
    have hc := hcount_le S p hS
    omega
  have hpureCounts (p : Q 4) (hp : p ∈ P) : count U p + 6 ≤ 6 * holes p := by
    have hb := hboundary p hp
    have hh : 2 ≤ holes p := by omega
    rcases (mem_filter.mp hp).2 with hC | hD
    · rw [hcount_eq C D p rfl (fun y hy a => hnDC y a hy)
        (fun _ => hC.2) (hpureC p hp hC.2)]
      have h := hpureCount C p hp (fun _ hx => mem_union_left D hx)
        (by simp [occ, hC.2]) (by simp [edges, hC.2, freeEdges])
      omega
    · rw [hcount_eq D C p (union_comm C D) (fun y hy a => hnCD y a hy)
        (fun _ => hD.1) (hpureD p hp hD.1)]
      have h := hpureCount D p hp (fun _ hx => mem_union_right C hx)
        (by simp [occ, hD.1]) (by simp [edges, hD.1, freeEdges])
      omega

  -- A mixed fibre sends only transverse edges into the pure banks.
  have hmixedDegree (S : Finset (Q 9)) (p : Q 4) (hp : p ∈ M)
      (hreg : ∀ y ∈ S, (directions S y).card = 3)
      (hstay : ∀ y ∈ S, ∀ a : Fin 9, flip y a ∈ U → flip y a ∈ S) :
      count S p + (freeEdges S (bank S p) A).card ≤ 3 * (R S p).card := by
    have hsum : count S p ≤ transverseDegree S (R S p) g := by
      unfold count transverseDegree
      rw [← sum_card_filter_comm (R S p) univ (fun y i => BalancedCriticalSpectrum.flip y (g i) ∈ S)]
      apply sum_le_sum
      intro y hy
      obtain ⟨hyS, _, hyp⟩ := hmemR.mp hy
      have hsub : directions L y ⊆
          ((univ : Finset (Fin 4)).filter (fun i => BalancedCriticalSpectrum.flip y (g i) ∈ S)).map g := by
        intro a ha
        have hx := hmemL.mp ((mem_directions L y a).mp ha)
        have haA : a ∉ A := by
          intro haA
          have hproj' := (hfreeProj y haA).trans hyp
          exact disjoint_left.mp hdis (hproj' ▸ hx.2.2) hp
        obtain ⟨i, rfl⟩ := (hcover a).mp haA
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hstay y hyS (g i) hx.1⟩, rfl⟩
      simpa only [card_map] using card_le_card hsub
    have hdegree := Q9FibreTransverseDegree.transverseDegree_add_freeEdges
      S hreg e g hcover (lift p) (!b)
    change transverseDegree S (R S p) g + (freeEdges S (R S p) A).card =
      3 * (R S p).card at hdegree
    have hreverse : (freeEdges S (bank S p) A).card = (freeEdges S (R S p) A).card := by
      rw [hrepr S p]
      exact freeEdges_card_flip S S A (lift p) b
    rw [hreverse]
    exact (Nat.add_le_add_right hsum _).trans_eq hdegree

  have hfullCount (S T : Finset (Q 9)) (p : Q 4) (hp : p ∈ M)
      (hST : U = S ∪ T)
      (hoff : ∀ y ∈ T, ∀ a : Fin 9, flip y a ∉ S)
      (hstay : ∀ y ∈ S, ∀ a : Fin 9, flip y a ∈ U → flip y a ∈ S)
      (hsep' : ∀ x ∈ T, ∀ y ∈ S, 2 ≤ hammingDist x y)
      (hmask : ∀ V ∈ minimumDisplacements T S b 2, ¬ V ⊆ A)
      (hreg : ∀ y ∈ S, (directions S y).card = 3)
      (hfive : (bank S p).card = 5) (hT : (bank T p).Nonempty)
      (hcap : (freeEdges S (bank S p) A).card ≤ 15)
      (hadj : ∀ i : Fin 4, flip p i ∈ P → bank T (flip p i) = ∅) :
      count U p ≤ 7 := by
    rw [hcount_eq S T p hST hoff (fun hp' => (disjoint_left.mp hdis hp' hp).elim) hadj]
    obtain ⟨x, hx⟩ := hT
    have hx' : x ∈ parityBank T A (lift p) b := by
      change x ∈ (restrictToFibre T A (lift p)).filter (fun y => parity y = b)
      rwa [← hrepr T p]
    have hS : parityBank S A (lift p) b = bank S p := (hrepr S p).symm
    have hcross (y : Q 9) (hy : y ∈ parityBank S A (lift p) b) : hammingDist x y = 4 := by
      obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx'
      obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
      exact five_axis_cross_distance b (lift p) A hA hsep' hmask hxT hyS hxb hyb hxF hyF
    have h5 : (parityBank S A (lift p) b).card = 5 := by rwa [hS]
    have h := Q9MixedOppositeBankLift.mixed_opposite_bank_lift b (lift p) e
      hx' hsep' (fun y hy => (hreg y hy).le) (by rw [h5]; decide) hcross
    obtain ⟨he, hseven⟩ := h.2.2.2 h5
    change (freeEdges S (parityBank S A (lift p) b) A).card = 2 * (R S p).card at he
    change (freeEdges S (parityBank S A (lift p) b) A).card ≤ 15 → (R S p).card ≤ 7 at hseven
    rw [hS] at he hseven
    have hr := hseven hcap
    have hdeg' := hmixedDegree S p hp hreg hstay
    omega
  have hstayC (y : Q 9) (hy : y ∈ C) (a : Fin 9) (hx : flip y a ∈ U) :
      flip y a ∈ C :=
    (mem_union.mp hx).resolve_right (hnCD y a hy)
  have hstayD (y : Q 9) (hy : y ∈ D) (a : Fin 9) (hx : flip y a ∈ U) :
      flip y a ∈ D :=
    (mem_union.mp hx).resolve_left (hnDC y a hy)
  have hsepDC (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
      2 ≤ hammingDist x y := by rw [hammingDist_comm]; exact hsep y hy x hx
  have hmaskDC (V : Finset (Fin 9)) (hV : V ∈ minimumDisplacements D C b 2) :
      ¬ V ⊆ A := hinside V (by simpa only [minimumDisplacements_swap_two D C b] using hV)
  have hfull (p : Q 4) (hp : p ∈ M) (hocc : occ p = 6) : count U p ≤ 7 := by
    obtain ⟨hpC, hpD⟩ := (mem_filter.mp hp).2
    have hshape := mixed_five_axis_fibre_shape b (lift p) e hsep hinside
      (by rw [← hrepr C p]; exact hpC) (by rw [← hrepr D p]; exact hpD)
    rw [← hrepr C p, ← hrepr D p] at hshape
    obtain ⟨hC, hD, _, hCD', hDC'⟩ := hshape
    have hCpos := card_pos.mpr hpC
    have hDpos := card_pos.mpr hpD
    have hcap := hmedgeOne p hp
    change (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card ≤ 15 at hcap
    change (bank C p).card + (bank D p).card = 6 at hocc
    by_cases hCfive : (bank C p).card = 5
    · apply hfullCount C D p hp rfl (fun y hy a => hnDC y a hy) hstayC hsepDC hmaskDC
        (fun y hy => regular_directions C hrC hy) hCfive hpD (by omega)
      intro i hi
      by_contra hDnonempty
      have hle : BalancedCriticalSpectrum.flip p i ∈ largeExposure := by
        refine mem_filter.mpr ⟨hi, i, ?_⟩
        rw [BalancedCriticalSpectrum.flip_flip]
        exact ⟨hp, Or.inr ⟨nonempty_iff_ne_empty.mpr hDnonempty, hCfive⟩⟩
      rw [hno] at hle
      exact notMem_empty _ hle
    · have hDfive : (bank D p).card = 5 := by
        by_contra hDfive
        have hCgt : 1 < (bank C p).card := by omega
        have hDgt : 1 < (bank D p).card := by omega
        have hCle := hDC' hDgt
        have hDle := hCD' hCgt
        omega
      apply hfullCount D C p hp (union_comm C D) (fun y hy a => hnCD y a hy) hstayD hsep hinside
        (fun y hy => regular_directions D hrD hy) hDfive hpC (by omega)
      intro i hi
      by_contra hCnonempty
      have hle : BalancedCriticalSpectrum.flip p i ∈ largeExposure := by
        refine mem_filter.mpr ⟨hi, i, ?_⟩
        rw [BalancedCriticalSpectrum.flip_flip]
        exact ⟨hp, Or.inl ⟨nonempty_iff_ne_empty.mpr hCnonempty, hDfive⟩⟩
      rw [hno] at hle
      exact notMem_empty _ hle

  have hfreeUnion (p : Q 4) : (freeEdges U (bank U p) A).card = edges p := by
    have hunion : freeEdges U (bank U p) A =
        freeEdges C (bank C p) A ∪ freeEdges D (bank D p) A := by
      rw [hbankUnion]
      ext v
      simp only [freeEdges, mem_filter, product_eq_sprod, mem_product, mem_union, U]
      constructor
      · rintro ⟨⟨hx | hx, ha⟩, hy⟩
        · exact Or.inl ⟨⟨hx, ha⟩, hstayC v.1 (hmemBank.mp hx).1 v.2 (mem_union.mpr hy)⟩
        · exact Or.inr ⟨⟨hx, ha⟩, hstayD v.1 (hmemBank.mp hx).1 v.2 (mem_union.mpr hy)⟩
      · rintro (⟨⟨hx, ha⟩, hy⟩ | ⟨⟨hx, ha⟩, hy⟩)
        · exact ⟨⟨Or.inl hx, ha⟩, Or.inl hy⟩
        · exact ⟨⟨Or.inr hx, ha⟩, Or.inr hy⟩
    rw [hunion, card_union_of_disjoint]
    exact disjoint_left.mpr fun v hvC hvD => disjoint_left.mp hCD
      (hmemBank.mp (mem_product.mp (mem_filter.mp hvC).1).1).1
      (hmemBank.mp (mem_product.mp (mem_filter.mp hvD).1).1).1
  have hmixedCount (p : Q 4) (hp : p ∈ M) :
      count U p ≤ 7 + 26 * (6 - occ p) := by
    by_cases hocc : occ p = 6
    · simpa only [hocc, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hfull p hp hocc
    · obtain ⟨hoccLt, hE⟩ := hdefective p hp hocc
      have hdeg' := hmixedDegree U p hp hdir (fun _ _ _ hx => hx)
      rw [hfreeUnion p, hE] at hdeg'
      have hR : (R U p).card ≤ 16 := by
        refine (card_le_card (t := parityBank univ A (lift p) (!b)) ?_).trans_eq
          (five_axis_parity_fibre_card e (lift p) (!b))
        intro y hy
        obtain ⟨_, hyF, hyb⟩ := mem_parityBank.mp hy
        exact mem_parityBank.mpr ⟨mem_univ _, hyF, hyb⟩
      have hcount33 : count U p ≤ 33 := by omega
      omega
  exact ⟨hpureCounts, hmixedCount⟩

end Q9FivePureEndpointSupply
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
