/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedOppositeBankLift
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Projection to five free axes controls the majority component's opposite bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.CubicContactDistance

/-! Lift the mixed five-cube shell bound to the opposite parity bank of a Q9 fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBankLift

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre freeEdges)
open Q9FibreTransverseDegree (parityBank)
open Q9MixedOppositeBank (mixed_opposite_bank neighborCount)
open CubicContactDistance (hamming_flip_of_ne)
open private mem_parityBank freeEdges_card_flip from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private even_diff_of_parity_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangUnitSupportGap

/-- Four chosen points on the distance-four shell exclude the antipode from the
opposite bank. A full chosen bank contributes two free edges per opposite point. -/
theorem mixed_opposite_bank_lift {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {x : Q 9} (hx : x ∈ parityBank C (univ.map e) z b)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (hdegree : ∀ r ∈ D, (directions D r).card ≤ 3) :
    let A := univ.map e
    let L := parityBank D A z b
    let R := parityBank D A z (!b)
    let E := (freeEdges D L A).card
    4 ≤ L.card →
    (∀ y ∈ L, hammingDist x y = 4) →
    (∀ r ∈ R, hammingDist x r = 3) ∧
      R.card ≤ 10 ∧
      E ≤ 2 * R.card ∧
      (L.card = 5 → E = 2 * R.card ∧ (E ≤ 15 → R.card ≤ 7)) := by
  classical
  intro A L R E hLcard hcross
  obtain ⟨hxC, hxF, hxb⟩ := mem_parityBank.mp hx
  let project (u : Q 9) : Q 5 := u ∘ e
  have hdist {u v : Q 9} (hu : sameFibre A z u) (hv : sameFibre A z v) :
      hammingDist (project u) (project v) = hammingDist u v := by
    unfold hammingDist
    apply card_bij (fun i _ => e i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact e.injective hij
    · intro j hj
      have hd := (mem_filter.mp hj).2
      have hjA : j ∈ A := by
        by_contra hn
        exact hd ((hu j hn).trans (hv j hn).symm)
      obtain ⟨i, _, rfl⟩ := mem_map.mp hjA
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
  have hproject : Set.InjOn project {u | sameFibre A z u} := by
    intro u hu v hv huv
    funext j
    by_cases hj : j ∈ A
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact congrFun huv i
    · exact (hu j hj).trans (hv j hj).symm
  have hLimage : (L.image project).card = L.card :=
    card_image_of_injOn (fun _ hu _ hv => hproject (mem_parityBank.mp hu).2.1
      (mem_parityBank.mp hv).2.1)
  have hRimage : (R.image project).card = R.card :=
    card_image_of_injOn (fun _ hu _ hv => hproject (mem_parityBank.mp hu).2.1
      (mem_parityBank.mp hv).2.1)

  -- Free directions out of an opposite point correspond to its projected chosen neighbours.
  let freeDegree (r : Q 9) := (A.filter fun j => flip r j ∈ D).card
  have hneighbors (r : Q 9) (hr : r ∈ R) :
      freeDegree r = neighborCount (L.image project) (project r) := by
    obtain ⟨_, hrF, hrb⟩ := mem_parityBank.mp hr
    have hflipF {j : Fin 9} (hjA : j ∈ A) : sameFibre A z (flip r j) :=
      fun i hi => (flip_same_fibre hjA i hi).trans (hrF i hi)
    unfold freeDegree neighborCount
    apply card_bij (fun j _ => project (flip r j))
    · intro j hj
      obtain ⟨hjA, hjD⟩ := mem_filter.mp hj
      have hL : flip r j ∈ L :=
        mem_parityBank.mpr ⟨hjD, hflipF hjA, by rw [parity_flip, hrb, Bool.not_not]⟩
      exact mem_filter.mpr
        ⟨mem_image_of_mem _ hL, (hdist hrF (hflipF hjA)).trans (flip_adj r j)⟩
    · intro j hj k hk he
      exact flip_injective r
        (hproject (hflipF (mem_filter.mp hj).1) (hflipF (mem_filter.mp hk).1) he)
    · intro v hv
      obtain ⟨hvL, hvadj⟩ := mem_filter.mp hv
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hvL
      obtain ⟨hyD, hyF, _⟩ := mem_parityBank.mp hy
      have hadj := (hdist hrF hyF).symm.trans hvadj
      have hne : r ≠ y := hammingDist_pos.mp (by rw [hadj]; decide)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hjA : j ∈ A := by
        by_contra hn
        exact hj ((hrF j hn).trans (hyF j hn).symm)
      have hflip := hamming_flip_of_ne hj
      have hyflip : flip r j = y := hammingDist_eq_zero.mp (by omega)
      exact ⟨j, mem_filter.mpr ⟨hjA, hyflip.symm ▸ hyD⟩, congrArg project hyflip⟩

  have hshell := mixed_opposite_bank (project x) (L.image project) (R.image project)
    (by rwa [hLimage])
    (by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact (hdist hxF (mem_parityBank.mp hy).2.1).trans (hcross y hy))
    (by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
      obtain ⟨hrD, hrF, hrb⟩ := mem_parityBank.mp hr
      rw [hdist hxF hrF, hammingDist_comm x r]
      have hge : 2 ≤ hammingDist r x := by
        rw [hammingDist_comm]
        exact hsep x hxC r hrD
      have hne : r ≠ x := hammingDist_pos.mp (by omega)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have heven : Even (hammingDist (flip r j) x) := by
        apply even_diff_of_parity_eq
        change parity (flip r j) = parity x
        rw [parity_flip, hrb, Bool.not_not, hxb]
      have hflip := hamming_flip_of_ne hj
      rw [← hflip]
      exact heven.add_odd odd_one)
    (by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
      obtain ⟨hrD, hrF, _⟩ := mem_parityBank.mp hr
      rw [hdist hxF hrF]
      exact hsep x hxC r hrD)
    (by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
      rw [← hneighbors r hr]
      exact (card_le_card fun j hj => (mem_directions D r j).mpr (mem_filter.mp hj).2).trans
        (hdegree r (mem_parityBank.mp hr).1))
  obtain ⟨hdistThree, hRbound, hdegTwo, hdegFull⟩ := hshell

  have hsum : E = ∑ r ∈ R, freeDegree r := by
    change (freeEdges D L A).card = _
    rw [show (freeEdges D L A).card = (freeEdges D R A).card from
      freeEdges_card_flip D D A z b]
    simp only [freeEdges, freeDegree, card_filter, product_eq_sprod, sum_product]
  refine ⟨?_, hRimage ▸ hRbound, ?_, ?_⟩
  · intro r hr
    rw [← hdist hxF (mem_parityBank.mp hr).2.1]
    exact hdistThree _ (mem_image_of_mem _ hr)
  · rw [hsum]
    calc
      _ ≤ ∑ r ∈ R, 2 := sum_le_sum fun r hr =>
        (hneighbors r hr).trans_le (hdegTwo _ (mem_image_of_mem _ hr))
      _ = _ := by simp [Nat.mul_comm]
  · intro hfive
    have heq : E = 2 * R.card := by
      rw [hsum]
      calc
        _ = ∑ r ∈ R, 2 := sum_congr rfl fun r hr =>
          (hneighbors r hr).trans (hdegFull (hLimage.trans hfive) _ (mem_image_of_mem _ hr))
        _ = _ := by simp [Nat.mul_comm]
    exact ⟨heq, fun hcap => by omega⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBankLift
