/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase14Mixed
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic vertices in a mixed bank with two transverse sources need a free chosen neighbour. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.CubicContactDistance

/-! The local mixed-bank capacity used in the structural exclusion of fourteen-pure case 14. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase14Mixed

open Finset
open scoped BigOperators Classical
open BalancedCriticalSpectrum (Q flip)
open Q9MixedOppositeBank (neighborCount)
open private agreement card_agreement_add_hammingDist hammingDist_eq_card_symmDiff
  card_symmDiff_add_twice_inter adj_iff_agreement_subset from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
open private card_le_of_distances from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisFibreCapacity

private theorem shell_agreement_singleton {x y : Q 5} (h : hammingDist x y = 4) :
    ∃ i, agreement x y = {i} := by
  apply card_eq_one.mp
  have hsum := card_agreement_add_hammingDist x y
  omega

/-- For at least three selected shell points, a position has a unique selected
neighbour exactly when its two agreement coordinates straddle the selected
and unselected shell axes. -/
theorem single_neighbour_positions_card (x : Q 5) (L : Finset (Q 5))
    (hshell : ∀ y ∈ L, hammingDist x y = 4) (hlarge : 3 ≤ L.card) :
    (univ.filter fun r : Q 5 => neighborCount L r = 1).card = L.card * (5 - L.card) := by
  classical
  let shellPoint (i : Fin 5) := (agreement x).symm {i}
  let T := univ.filter fun i => shellPoint i ∈ L
  have hTmem (i : Fin 5) : i ∈ T ↔ shellPoint i ∈ L := by simp [T]
  have haxis (i : Fin 5) : agreement x (shellPoint i) = {i} :=
    (agreement x).apply_symm_apply _
  have haxis_injective : Function.Injective shellPoint := by
    intro i j hij
    simpa only [haxis, singleton_inj] using congrArg (agreement x) hij
  have hrepr (y : Q 5) (hy : y ∈ L) : ∃ i ∈ T, shellPoint i = y := by
    obtain ⟨i, hi⟩ := shell_agreement_singleton (hshell y hy)
    have he := (agreement x).injective ((haxis i).trans hi.symm)
    exact ⟨i, (hTmem i).mpr (he.symm ▸ hy), he⟩
  have hTcard : T.card = L.card := by
    calc
      T.card = (T.image shellPoint).card := (card_image_of_injective _ haxis_injective).symm
      _ = L.card := congrArg card (by
        ext y
        exact ⟨fun h => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp h
          exact (hTmem i).mp hi, fun hy => mem_image.mpr (hrepr y hy)⟩)
  have hcount (r : Q 5) (hr : (agreement x r).card = 2) :
      neighborCount L r = ((agreement x r) ∩ T).card := by
    symm
    unfold neighborCount
    apply card_bij (fun i _ => shellPoint i)
    · intro i hi
      obtain ⟨hiR, hiT⟩ := mem_inter.mp hi
      refine mem_filter.mpr ⟨(hTmem i).mp hiT, ?_⟩
      apply (adj_iff_agreement_subset hr (by simp [haxis])).mpr
      simpa only [haxis, singleton_subset_iff] using hiR
    · exact fun i _ j _ h => haxis_injective h
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := hrepr y (mem_filter.mp hy).1
      have hsub := (adj_iff_agreement_subset hr (by simp [haxis])).mp (mem_filter.mp hy).2
      exact ⟨i, mem_inter.mpr ⟨by simpa only [haxis, singleton_subset_iff] using hsub, hi⟩, rfl⟩
  have hagree_two (r : Q 5) (hr : neighborCount L r = 1) : (agreement x r).card = 2 := by
    have hpos : 0 < neighborCount L r := by omega
    obtain ⟨y, hy⟩ : (L.filter fun y => hammingDist r y = 1).Nonempty := card_pos.mp hpos
    obtain ⟨i, _, rfl⟩ := hrepr y (mem_filter.mp hy).1
    have hdist := (mem_filter.mp hy).2
    rw [hammingDist_eq_card_symmDiff x, haxis] at hdist
    have hsplit := card_symmDiff_add_twice_inter (agreement x r) ({i} : Finset (Fin 5))
    have hle : (agreement x r ∩ {i}).card ≤ 1 := by
      exact (card_le_card inter_subset_right).trans_eq (card_singleton i)
    simp only [hdist, card_singleton] at hsplit
    by_contra hne
    have hzero : agreement x r = ∅ := card_eq_zero.mp (by omega)
    have hall : ∀ y ∈ L, hammingDist r y = 1 := by
      intro y hy
      obtain ⟨j, hj⟩ := shell_agreement_singleton (hshell y hy)
      simp [hammingDist_eq_card_symmDiff x, hzero, hj, Finset.symmDiff_def]
    rw [neighborCount, filter_eq_self.mpr hall] at hr
    omega
  let cross := T.product (univ \ T)
  let pairPoint (ij : Fin 5 × Fin 5) := (agreement x).symm {ij.1, ij.2}
  have hpair (ij : Fin 5 × Fin 5) : agreement x (pairPoint ij) = {ij.1, ij.2} :=
    (agreement x).apply_symm_apply _
  have hcard : cross.card = (univ.filter fun r : Q 5 => neighborCount L r = 1).card := by
    apply card_bij (fun ij _ => pairPoint ij)
    · rintro ⟨i, j⟩ hij
      have hi := (mem_product.mp hij).1
      have hj := (mem_sdiff.mp (mem_product.mp hij).2).2
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [hcount _ (by rw [hpair, card_pair hne]), hpair]
      have hinter : ({i, j} : Finset (Fin 5)) ∩ T = {i} := by
        ext k
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hk⟩
          · rfl
          · exact (hj hk).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hi⟩
      rw [hinter, card_singleton]
    · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl he
      have hi := (mem_product.mp hij).1
      have hj := (mem_sdiff.mp (mem_product.mp hij).2).2
      have hk := (mem_product.mp hkl).1
      have hl := (mem_sdiff.mp (mem_product.mp hkl).2).2
      have heq : ({i, j} : Finset (Fin 5)) = {k, l} := by
        simpa only [hpair] using congrArg (agreement x) he
      have hik : i = k := by
        have hmem : i ∈ ({k, l} : Finset (Fin 5)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hmem with h | h
        · exact h
        · exact (hl (mem_singleton.mp h ▸ hi)).elim
      have hjl : j = l := by
        have hmem : j ∈ ({k, l} : Finset (Fin 5)) := heq ▸ (by simp)
        rcases mem_insert.mp hmem with h | h
        · exact (hj (h.symm ▸ hk)).elim
        · exact mem_singleton.mp h
      exact Prod.ext hik hjl
    · intro r hr
      have hdeg := (mem_filter.mp hr).2
      have hr2 := hagree_two r hdeg
      have hi1 := (hcount r hr2).symm.trans hdeg
      obtain ⟨i, hi⟩ := card_eq_one.mp hi1
      have hsplit := card_inter_add_card_sdiff (agreement x r) T
      obtain ⟨j, hj⟩ := card_eq_one.mp (show (agreement x r \ T).card = 1 by omega)
      have himem : i ∈ agreement x r ∩ T := by simp [hi]
      have hjmem : j ∈ agreement x r \ T := by simp [hj]
      have hij : i ≠ j := fun h =>
        (mem_sdiff.mp hjmem).2 (h ▸ (mem_inter.mp himem).2)
      refine ⟨(i, j), mem_product.mpr ⟨(mem_inter.mp himem).2,
        mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hjmem).2⟩⟩, ?_⟩
      apply (agreement x).injective
      rw [hpair]
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mp himem).1 (singleton_subset_iff.mpr (mem_sdiff.mp hjmem).1)
      · rw [hr2, card_pair hij]
  rw [← hcard, show cross.card = T.card * (univ \ T).card from card_product _ _,
    card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTcard]

/-- The opposite count is bounded by the free-edge budget, with the sharper
one-neighbour charge for three or more chosen shell points. -/
theorem distance_four_shell_capacity (x : Q 5) (L R : Finset (Q 5))
    (hshell : ∀ y ∈ L, hammingDist x y = 4)
    (hpositive : ∀ r ∈ R, 0 < neighborCount L r)
    (hbudget : ∑ r ∈ R, neighborCount L r ≤ 3 * L.card) :
    R.card ≤ 3 * L.card ∧
      (L.card = 3 → R.card ≤ 7) ∧ (L.card = 4 → R.card ≤ 8) ∧
      (L.card = 5 → R.card ≤ 7) ∧ L.card + R.card ≤ 12 := by
  classical
  have hL : L.card ≤ 5 :=
    card_le_of_distances fun y hy => by rw [hshell y hy]
  have hR : R.card ≤ 3 * L.card := by
    calc
      R.card = ∑ r ∈ R, 1 := by simp
      _ ≤ ∑ r ∈ R, neighborCount L r :=
        sum_le_sum fun r hr => hpositive r hr
      _ ≤ 3 * L.card := hbudget
  have hcharge (hlarge : 3 ≤ L.card) :
      2 * R.card ≤ 3 * L.card + L.card * (5 - L.card) := by
    have hone := card_le_card
      (filter_subset_filter (p := fun r => neighborCount L r = 1) (subset_univ R))
    rw [single_neighbour_positions_card x L hshell hlarge] at hone
    calc
      2 * R.card = ∑ r ∈ R, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ r ∈ R, (neighborCount L r + if neighborCount L r = 1 then 1 else 0) := by
        apply sum_le_sum
        intro r hr
        have hp := hpositive r hr
        split <;> omega
      _ = (∑ r ∈ R, neighborCount L r) + (R.filter fun r => neighborCount L r = 1).card := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
      _ ≤ _ := Nat.add_le_add hbudget hone
  have hthree (h : L.card = 3) : R.card ≤ 7 := by
    have hc := hcharge (by omega)
    rw [h] at hc
    omega
  have hfour (h : L.card = 4) : R.card ≤ 8 := by
    have hc := hcharge (by omega)
    rw [h] at hc
    omega
  have hfive (h : L.card = 5) : R.card ≤ 7 := by
    have hc := hcharge (by omega)
    rw [h] at hc
    omega
  refine ⟨hR, hthree, hfour, hfive, ?_⟩
  rcases (show L.card ≤ 2 ∨ L.card = 3 ∨ L.card = 4 ∨ L.card = 5 by omega) with
    h | h | h | h
  · omega
  · have := hthree h
    omega
  · have := hfour h
    omega
  · have := hfive h
    omega


open BalancedCriticalSpectrum (flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (transverse lift incoming chosenSupport mem_incoming mem_chosenSupport_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9FibreTransverseDegree (parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open CubicContactDistance (hamming_flip_of_ne)
open private lift_transverse lift_of_project flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_cross_distance mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private sum_card_filter_comm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private freeAxis_cover wordBank mem_wordBank bank_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar

/-- The first five axes of the standard split are the free coordinates. -/
abbrev free : Fin 5 ↪ Fin 9 := Fin.castAddEmb 4

private theorem bank_eq_parityBank (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    bank C transverse b p = parityBank C (univ.map free) (lift (fun _ => false) p) b :=
  Q9TransverseEdgeProfile.bank_eq_parityBank C transverse free freeAxis_cover b p
    (lift_transverse _ p)

open Classical in
private theorem hammingDist_lift (u v : Q 5) (p : Q 4) :
    hammingDist (lift u p) (lift v p) = hammingDist u v := by
  symm
  unfold hammingDist
  apply card_bij (fun i _ => free i)
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change lift u p (i.castAdd 4) ≠ lift v p (i.castAdd 4)
    simpa [lift] using (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => free.injective h
  · intro k hk
    have hne := (mem_filter.mp hk).2
    have hfree : k ∈ univ.map free := by
      by_contra h
      obtain ⟨j, rfl⟩ := (freeAxis_cover k).mp h
      exact hne ((congrFun (lift_transverse u p) j).trans (congrFun (lift_transverse v p) j).symm)
    obtain ⟨i, _, rfl⟩ := mem_map.mp hfree
    change lift u p (i.castAdd 4) ≠ lift v p (i.castAdd 4) at hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [lift] using hne⟩, rfl⟩

private theorem card_directions_eq_neighborCount (S : Finset (Q 5)) (r : Q 5) :
    (directions S r).card = neighborCount S r := by
  classical
  unfold neighborCount
  apply card_bij (fun i _ => flip r i)
  · intro i hi
    exact mem_filter.mpr ⟨(mem_directions S r i).mp hi, flip_adj r i⟩
  · exact fun _ _ _ _ h => flip_injective r h
  · intro y hy
    obtain ⟨hyS, hd⟩ := mem_filter.mp hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by omega : 0 < hammingDist r y))
    have hflip := hamming_flip_of_ne hi
    have he : flip r i = y := hammingDist_eq_zero.mp (by omega)
    exact ⟨i, (mem_directions S r i).mpr (he.symm ▸ hyS), he⟩

/-- At most two occupied transverse source banks force each cubic opposite
vertex to use a free edge to the chosen bank. -/
theorem opposite_has_free_chosen_neighbour {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hreg : ∀ x ∈ C, (directions C x).card = 3)
    (hin : (incoming (chosenSupport C b) p).card ≤ 2)
    {u : Q 5} (hu : lift u p ∈ bank C transverse (!b) p) :
    ∃ i : Fin 5, lift (flip u i) p ∈ bank C transverse b p := by
  classical
  obtain ⟨huC, hub, _⟩ := mem_bank.mp hu
  have hpar (k : Fin 9) : parity (flip (lift u p) k) = b := by
    rw [parity_flip, hub, Bool.not_not]
  by_contra! hnone
  have hsub : directions C (lift u p) ⊆ (incoming (chosenSupport C b) p).map transverse := by
    intro k hk
    have hmem := (mem_directions _ _ _).mp hk
    revert hmem
    refine Fin.addCases (m := 5) (n := 4) (motive := fun k =>
      flip (lift u p) k ∈ C → k ∈ (incoming (chosenSupport C b) p).map transverse)
      ?_ ?_ k
    · intro i hi
      exact (hnone i (mem_bank.mpr ⟨by simpa only [flip_lift_free] using hi,
        by simpa only [flip_lift_free] using hpar (i.castAdd 4), lift_transverse _ _⟩)).elim
    · intro i hi
      change flip (lift u p) (transverse i) ∈ C at hi
      exact mem_map.mpr ⟨i, mem_incoming.mpr (mem_chosenSupport_iff.mpr ⟨u,
        by simpa only [flip_lift_transverse] using hi,
        by simpa only [flip_lift_transverse] using hpar (transverse i)⟩), rfl⟩
  have h := card_le_card hsub
  rw [hreg _ huC, card_map] at h
  omega

/-- In a standard five-free-axis bank, the cubic colour has at most twelve
vertices if its chosen bank lies on the distance-four shell of a chosen point
of the other colour and at most two transverse chosen banks can supply edges. -/
theorem mixed_bank_capacity_of_cross_distance_four
    {C : Finset (Q 9)} {b : Bool} {p : Q 4} {x : Q 9}
    (hx : x ∘ transverse = p)
    (hcross : ∀ y ∈ bank C transverse b p, hammingDist x y = 4)
    (hreg : ∀ y ∈ C, (directions C y).card = 3)
    (hin : (incoming (chosenSupport C b) p).card ≤ 2) :
    let m := (bank C transverse b p).card
    let k := (bank C transverse (!b) p).card
    k ≤ 3 * m ∧ (m = 3 → k ≤ 7) ∧ (m = 4 → k ≤ 8) ∧ (m = 5 → k ≤ 7) ∧
      m + k ≤ 12 := by
  classical
  let L := wordBank C b p
  let R := wordBank C (!b) p
  have hxlift : lift (x ∘ free) p = x := by
    rw [← hx]
    exact lift_of_project x
  have hshell (y : Q 5) (hy : y ∈ L) : hammingDist (x ∘ free) y = 4 := by
    obtain ⟨hyC, hyb⟩ := mem_wordBank.mp hy
    rw [← hammingDist_lift _ _ p, hxlift]
    exact hcross _ (mem_bank.mpr ⟨hyC, hyb, lift_transverse y p⟩)
  have hpositive (r : Q 5) (hr : r ∈ R) : 0 < neighborCount L r := by
    obtain ⟨hrC, hrb⟩ := mem_wordBank.mp hr
    obtain ⟨i, hi⟩ := opposite_has_free_chosen_neighbour hreg hin
      (mem_bank.mpr ⟨hrC, hrb, lift_transverse r p⟩)
    obtain ⟨hiC, hib, _⟩ := mem_bank.mp hi
    rw [← card_directions_eq_neighborCount]
    exact card_pos.mpr ⟨i, (mem_directions L r i).mpr (mem_wordBank.mpr ⟨hiC, hib⟩)⟩
  have hbudget : ∑ r ∈ R, neighborCount L r ≤ 3 * L.card := by
    simp only [neighborCount]
    rw [sum_card_filter_comm R L (fun r y => hammingDist r y = 1)]
    calc
      _ ≤ ∑ y ∈ L, 3 := by
        apply sum_le_sum
        intro y hy
        simp only [hammingDist_comm _ y]
        rw [show (R.filter fun r => hammingDist y r = 1).card = (directions R y).card from
          (card_directions_eq_neighborCount R y).symm]
        rw [← card_map free]
        apply (card_le_card ?_).trans_eq (hreg _ (mem_wordBank.mp hy).1)
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        apply (mem_directions _ _ _).mpr
        change flip (lift y p) (i.castAdd 4) ∈ C
        rw [flip_lift_free]
        exact (mem_wordBank.mp ((mem_directions _ _ _).mp hi)).1
      _ = _ := by simp [Nat.mul_comm]
  simpa only [L, R, ← bank_card] using distance_four_shell_capacity (x ∘ free) L R
    hshell hpositive hbudget

/-- Same-parity cross distances in a standard mixed bank are four when no
realized distance-two displacement lies in the free coordinates. -/
theorem mixed_bank_cross_distance_four {C D : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    {x y : Q 9} (hx : x ∈ bank C transverse b p) (hy : y ∈ bank D transverse b p) :
    hammingDist x y = 4 := by
  rw [bank_eq_parityBank] at hx hy
  obtain ⟨hxC, hxF, hxb⟩ := mem_parityBank.mp hx
  obtain ⟨hyD, hyF, hyb⟩ := mem_parityBank.mp hy
  exact five_axis_cross_distance b _ (univ.map free) (by simp)
    hsep hmask hxC hyD hxb hyb hxF hyF

/-- The opposite colour's chosen point supplies the shell in a standard mixed
bank with at most two incoming directions for the colour being counted. -/
theorem mixed_bank_capacity {C D : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hreg : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hin : (incoming (chosenSupport C b) p).card ≤ 2)
    (hD : (bank D transverse b p).Nonempty) :
    let m := (bank C transverse b p).card
    let k := (bank C transverse (!b) p).card
    k ≤ 3 * m ∧ (m = 3 → k ≤ 7) ∧ (m = 4 → k ≤ 8) ∧ (m = 5 → k ≤ 7) ∧
      m + k ≤ 12 := by
  obtain ⟨x, hx⟩ := hD
  exact mixed_bank_capacity_of_cross_distance_four (mem_bank.mp hx).2.2
    (fun y hy => (hammingDist_comm x y).trans (mixed_bank_cross_distance_four hsep hmask hy hx))
    (fun _ hy => regular_directions C hreg hy) hin

/-- The chosen counts in a mixed bank are between one and five. Either one
colour has a single chosen point or both colours have exactly two. -/
theorem mixed_bank_chosen_shape {C D : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hC : (bank C transverse b p).Nonempty) (hD : (bank D transverse b p).Nonempty) :
    let a := (bank C transverse b p).card
    let x := (bank D transverse b p).card
    1 ≤ a ∧ a ≤ 5 ∧ 1 ≤ x ∧ x ≤ 5 ∧ (min a x = 1 ∨ (a = 2 ∧ x = 2)) := by
  intro a x
  have ha := card_pos.mpr hC
  have hx := card_pos.mpr hD
  have hshape := mixed_five_axis_fibre_shape b (lift (fun _ => false) p) free hsep hmask
    (show (parityBank C (univ.map free) _ b).Nonempty from bank_eq_parityBank C b p ▸ hC)
    (show (parityBank D (univ.map free) _ b).Nonempty from bank_eq_parityBank D b p ▸ hD)
  change (parityBank C (univ.map free) (lift (fun _ => false) p) b).card ≤ 5 ∧
    (parityBank D (univ.map free) (lift (fun _ => false) p) b).card ≤ 5 ∧ _ at hshape
  have ⟨hale, hxle, _, hax, hxa⟩ := hshape
  rw [← bank_eq_parityBank] at hale hxle
  change 1 < (parityBank C (univ.map free) (lift (fun _ => false) p) b).card →
    (parityBank D (univ.map free) (lift (fun _ => false) p) b).card ≤ 2 at hax
  change 1 < (parityBank D (univ.map free) (lift (fun _ => false) p) b).card →
    (parityBank C (univ.map free) (lift (fun _ => false) p) b).card ≤ 2 at hxa
  rw [← bank_eq_parityBank, ← bank_eq_parityBank] at hax hxa
  dsimp only [a, x]
  refine ⟨ha, hale, hx, hxle, ?_⟩
  by_cases h : min (bank C transverse b p).card (bank D transverse b p).card = 1
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by omega⟩

open Q9FourteenPureCandidate (Candidate)
open Q9ChosenBankTransport (maskWord)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open private encode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-- The total count in a bank of the normalized layout is the sum of its parity counts. -/
private theorem normalized_card (C : Finset (Q 9)) (p : Q 4) :
    (C.filter fun x => x ∘ transverse = p).card =
      (bank C transverse false p).card + (bank C transverse true p).card := by
  classical
  have hsplit : C.filter (fun x => x ∘ transverse = p) =
      bank C transverse false p ∪ bank C transverse true p := by
    ext x
    simp only [mem_filter, mem_union, mem_bank]
    cases parity x <;> simp
  rw [hsplit, card_union_of_disjoint]
  exact disjoint_left.mpr (fun x hx hy => by
    have he := (mem_bank.mp hx).2.1.symm.trans (mem_bank.mp hy).2.1
    cases he)

private theorem incoming_card_eq {C : Finset (Q 9)} {S : Finset Mask}
    (hC : chosenSupport C false = S.map cubeMask.toEmbedding) (p : Mask) :
    (incoming (chosenSupport C false) (cubeMask p)).card =
      (univ.filter fun i : Fin 4 => maskFlip p i ∈ S).card := by
  congr 1
  ext i
  simp only [mem_incoming, hC, mem_map_equiv, mem_filter, mem_univ, true_and]
  rw [encode_flip, cubeMask.symm_apply_apply]

private theorem chosen_nonempty {C : Finset (Q 9)} {S : Finset Mask}
    (hC : chosenSupport C false = S.map cubeMask.toEmbedding)
    {p : Mask} (hp : p ∈ S) : (bank C transverse false (cubeMask p)).Nonempty := by
  have h : cubeMask p ∈ chosenSupport C false := by simp [hC, hp]
  simpa only [chosenSupport, mem_filter, mem_univ, true_and] using h

/-- The four local capacity bounds for the two colours in case 14's two mixed
banks. The supports are the occupied chosen masks of the specified layout. -/
theorem case14_mixed_banks_le_twelve {R B : Finset (Q 9)}
    (h : Candidate R B)
    (hR : chosenSupport R false =
      ({0, 1, 3, 4, 5, 7, 9, 13} : Finset Mask).map cubeMask.toEmbedding)
    (hB : chosenSupport B false =
      ({0, 2, 3, 6, 8, 10, 11, 12, 14, 15} : Finset Mask).map cubeMask.toEmbedding)
    (p : Mask) (hp : p = 0 ∨ p = 3) :
    (R.filter fun x => x ∘ transverse = maskWord p).card ≤ 12 ∧
      (B.filter fun x => x ∘ transverse = maskWord p).card ≤ 12 := by
  have hword : ∀ q : Mask, maskWord q = cubeMask q := by decide
  have hfree : (univ.map free : Finset (Fin 9)) = {0, 1, 2, 3, 4} := by decide
  have hinR : (incoming (chosenSupport R false) (cubeMask p)).card ≤ 2 := by
    rw [incoming_card_eq hR]
    rcases hp with rfl | rfl <;> decide
  have hinB : (incoming (chosenSupport B false) (cubeMask p)).card ≤ 2 := by
    rw [incoming_card_eq hB]
    rcases hp with rfl | rfl <;> decide
  have hRne := chosen_nonempty hR (p := p) (by rcases hp with rfl | rfl <;> decide)
  have hBne := chosen_nonempty hB (p := p) (by rcases hp with rfl | rfl <;> decide)
  have hswap := h.swap
  constructor <;> rw [hword, normalized_card]
  · exact (mixed_bank_capacity h.sep (by simpa only [hfree] using h.inside)
      h.regularR hinR hBne).2.2.2.2
  · exact (mixed_bank_capacity hswap.sep (by simpa only [hfree] using hswap.inside)
      h.regularB hinB hRne).2.2.2.2

#print axioms single_neighbour_positions_card
#print axioms distance_four_shell_capacity
#print axioms opposite_has_free_chosen_neighbour
#print axioms mixed_bank_capacity_of_cross_distance_four
#print axioms mixed_bank_cross_distance_four
#print axioms mixed_bank_capacity
#print axioms mixed_bank_chosen_shape
#print axioms case14_mixed_banks_le_twelve

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase14Mixed
