/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThreeLeafStar
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three synchronized leaf banks force every direction count to be divisible by three. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! The fully pure three-leaf star layout with parallel transverse bit 4. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLeafStar

open Finset
open scoped BigOperators Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching switchingVector
  directionEdges directionEndpoints direction_edge_count)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions regular_directions exterior_even)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport
open Q9MonochromaticProfiles (cubeMask)
open private lift_transverse lift_of_project flip_lift_free flip_lift_transverse
  transportSign_sq from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private endpoint_card_twice from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum

private theorem incidence_symm {n : ℕ} (A B : Finset (Q n)) :
    (∑ u ∈ A, (directions B u).card) = ∑ v ∈ B, (directions A v).card := by
  simp only [directions, card_eq_sum_ones, sum_filter]
  rw [sum_comm, sum_comm (s := B)]
  apply sum_congr rfl
  intro i _
  simp only [← sum_filter, ← card_eq_sum_ones]
  refine card_bij (fun u _ => flip u i) ?_ ?_ ?_
  · intro u hu
    obtain ⟨huA, huB⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huB, by simpa only [BalancedCriticalSpectrum.flip_flip] using huA⟩
  · intro u _ v _ huv
    simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun w => flip w i) huv
  · intro v hv
    obtain ⟨hvB, hvA⟩ := mem_filter.mp hv
    exact ⟨flip v i, mem_filter.mpr ⟨hvA, by simpa only [BalancedCriticalSpectrum.flip_flip] using hvB⟩, BalancedCriticalSpectrum.flip_flip v i⟩

/-- A cubic three-leaf star with synchronized leaf fibres has a multiple of three
edges in each star direction, when its vertex count is six times that edge count. -/
theorem three_dvd_inter_card {n : ℕ} (U L : Finset (Q n))
    (hcenter : ∀ u ∈ U ∩ L, (directions U u).card = 0)
    (hleaf : ∀ u ∈ U ∩ L, (directions L u).card = 2)
    (hcap : ∀ v ∈ L \ U, (directions L v).card ≤ 3)
    (hisotropic : U.card + 3 * L.card = 6 * (U ∩ L).card) :
    3 ∣ (U ∩ L).card := by
  let I := U ∩ L
  let B := L \ U
  have hsplit : B.card + I.card = L.card := by
    have hs : Disjoint B I := disjoint_left.mpr (fun _ hv hi => (mem_sdiff.mp hv).2 (mem_inter.mp hi).1)
    have he : B ∪ I = L := by ext v; simp [B, I]; tauto
    rw [← card_union_of_disjoint hs, he]
  have htwo (u : Q n) (hu : u ∈ I) : (directions B u).card = 2 := by
    have hzero := card_eq_zero.mp (hcenter u hu)
    have he : directions B u = directions L u := by
      ext i
      simp only [mem_directions, B, mem_sdiff]
      refine and_iff_left_of_imp (fun _ h => ?_)
      have hm := (mem_directions U u i).mpr h
      rw [hzero] at hm
      exact notMem_empty _ hm
    rw [he, hleaf u hu]
  have hbound : 2 * I.card ≤ 3 * B.card := by
    calc
      _ = ∑ _u ∈ I, (2 : ℕ) := by simp [Nat.mul_comm]
      _ = ∑ u ∈ I, (directions B u).card := sum_congr rfl (fun u hu => (htwo u hu).symm)
      _ = ∑ v ∈ B, (directions I v).card := incidence_symm I B
      _ ≤ ∑ _v ∈ B, (3 : ℕ) := by
        apply sum_le_sum
        intro v hv
        refine (card_le_card ?_).trans (hcap v hv)
        intro i hi
        rw [mem_directions] at hi ⊢
        exact (mem_inter.mp hi).2
      _ = _ := by simp [Nat.mul_comm]
  have hsub : I.card ≤ U.card := card_le_card inter_subset_left
  change U.card + 3 * L.card = 6 * I.card at hisotropic
  have : 3 * L.card = 5 * I.card := by omega
  refine ⟨2 * L.card - 3 * I.card, ?_⟩
  change I.card = _
  omega

#print axioms three_dvd_inter_card

private def parallel : Fin 4 := 2

private def starIndex : Fin 3 → Fin 4 := parallel.succAbove

private def bankWord (q : Q 3) (t : Bool) : Q 4 := parallel.insertNth t q

private def leaf (c : Q 3) (i : Fin 3) : Q 3 := flip c i

private def star (c : Q 3) : Finset (Q 3) := insert c (univ.image (leaf c))

/-- The banks of a three-leaf star in the quotient by transverse bit 4. -/
def support (c : Q 3) : Finset (Q 4) :=
  univ.filter fun p => p ∘ starIndex ∈ star c

private def bankDirections (c : Q 3) (p : Q 4) : Finset (Fin 4) :=
  univ.filter fun i => flip p i ∈ support c

private theorem exterior_geometry :
    ∀ c p, p ∉ support c → (bankDirections c p).card ≤ 2 := by decide

private theorem square_geometry :
    ∀ (c : Q 3) (t : Bool) (i j : Fin 3), i ≠ j →
      let p := flip (bankWord (leaf c i) t) (starIndex j)
      p ∉ support c ∧ bankDirections c p = {starIndex i, starIndex j} ∧
        flip p (starIndex i) = bankWord (leaf c j) t ∧
        flip p (starIndex j) = bankWord (leaf c i) t := by decide

private theorem center_mem_star (c : Q 3) : c ∈ star c := mem_insert_self _ _

private theorem leaf_mem_star (c : Q 3) (i : Fin 3) : leaf c i ∈ star c :=
  mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

private theorem leaf_ne_center : ∀ (c : Q 3) (i : Fin 3), leaf c i ≠ c := by decide

private theorem leaf_injective (c : Q 3) : Function.Injective (leaf c) :=
  BalancedCubeComponentBoundary.flip_injective c

private theorem leaf_geometry :
    ∀ (c : Q 3) (i j : Fin 3), flip (leaf c i) j ∈ star c ↔ i = j := by decide

@[simp] private theorem bankWord_parallel (q : Q 3) (t : Bool) :
    bankWord q t parallel = t := Fin.insertNth_apply_same _ _ _

@[simp] private theorem bankWord_starIndex (q : Q 3) (t : Bool) (i : Fin 3) :
    bankWord q t (starIndex i) = q i := Fin.insertNth_apply_succAbove _ _ _ _

@[simp] private theorem bankWord_project (q : Q 3) (t : Bool) :
    bankWord q t ∘ starIndex = q := funext (bankWord_starIndex q t)

private theorem bankWord_of_project (p : Q 4) :
    bankWord (p ∘ starIndex) (p parallel) = p :=
  Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩

@[simp] private theorem mem_support_bankWord {c q : Q 3} {t : Bool} :
    bankWord q t ∈ support c ↔ q ∈ star c := by simp [support]

private theorem flip_bank_parallel :
    ∀ (q : Q 3) (t : Bool), flip (bankWord q t) parallel = bankWord q (!t) := by decide

private theorem flip_bank_star :
    ∀ (q : Q 3) (t : Bool) (i : Fin 3),
      flip (bankWord q t) (starIndex i) = bankWord (flip q i) t := by decide

private def freeAxis : Fin 6 ↪ Fin 9 where
  toFun := Fin.lastCases (transverse parallel) (fun i => i.castAdd 4)
  inj' := by decide

private theorem freeAxis_castSucc (i : Fin 5) : freeAxis i.castSucc = i.castAdd 4 := by
  simp [freeAxis]

private def starAxis : Fin 3 ↪ Fin 9 where
  toFun i := transverse (starIndex i)
  inj' := by decide

private theorem free_ne_star : ∀ (i : Fin 6) (j : Fin 3), freeAxis i ≠ starAxis j := by decide

private theorem axes_cover : ∀ k : Fin 9, (∃ i, freeAxis i = k) ∨ (∃ j, starAxis j = k) := by
  decide

private def point (u : Q 6) (q : Q 3) : Q 9 :=
  lift (Fin.init u) (bankWord q (u (Fin.last 5)))

private theorem point_snoc (u : Q 5) (q : Q 3) (t : Bool) :
    point (Fin.snoc u t) q = lift u (bankWord q t) := by
  simp only [point, Fin.init_snoc, Fin.snoc_last]

private theorem point_free (u : Q 6) (q : Q 3) : point u q ∘ freeAxis = u := by
  funext i
  refine Fin.lastCases (motive := fun i => point u q (freeAxis i) = u i) ?_ (fun j => ?_) i
  · change point u q (transverse parallel) = _
    exact (congrFun (lift_transverse _ _) parallel).trans (bankWord_parallel _ _)
  · rw [freeAxis_castSucc]
    change lift (Fin.init u) _ (j.castAdd 4) = _
    exact Fin.append_left _ _ j

private def project (x : Q 9) : Q 3 := (x ∘ transverse) ∘ starIndex

@[simp] private theorem point_project (u : Q 6) (q : Q 3) : project (point u q) = q := by
  rw [project, point, lift_transverse, bankWord_project]

private theorem point_of_project (x : Q 9) : point (x ∘ freeAxis) (project x) = x := by
  have hfree : Fin.init (x ∘ freeAxis) = fun i : Fin 5 => x (i.castAdd 4) := by
    funext i
    exact congrArg x (freeAxis_castSucc i)
  rw [point, hfree]
  change lift _ (bankWord ((x ∘ transverse) ∘ starIndex) ((x ∘ transverse) parallel)) = x
  rw [bankWord_of_project]
  exact lift_of_project x

private theorem point_injective (q : Q 3) : Function.Injective (point · q) := by
  intro u v h
  exact (point_free u q).symm.trans
    ((congrArg (fun x : Q 9 => x ∘ freeAxis) h).trans (point_free v q))

private theorem flip_point_free (u : Q 6) (q : Q 3) (k : Fin 6) :
    flip (point u q) (freeAxis k) = point (flip u k) q := by
  obtain ⟨v, t, rfl⟩ : ∃ (v : Q 5) (t : Bool), Fin.snoc v t = u :=
    ⟨Fin.init u, u (Fin.last 5), Fin.snoc_init_self u⟩
  refine Fin.lastCases (motive := fun k => flip (point (Fin.snoc v t) q) (freeAxis k) =
      point (flip (Fin.snoc v t) k) q) ?_ (fun i => ?_) k
  · change flip (point (Fin.snoc v t) q) (transverse parallel) = _
    have hf : flip (Fin.snoc v t) (Fin.last 5) = Fin.snoc v (!t) := by
      simp only [BalancedCriticalSpectrum.flip, Fin.snoc_last, Fin.update_snoc_last]
    rw [hf, point_snoc, point_snoc, flip_lift_transverse, flip_bank_parallel]
  · rw [freeAxis_castSucc]
    have hf : flip (Fin.snoc v t) i.castSucc = Fin.snoc (flip v i) t := by
      simp only [BalancedCriticalSpectrum.flip, Fin.snoc_castSucc, ← Fin.snoc_update]
    rw [hf, point_snoc, point_snoc, flip_lift_free]

private theorem flip_point_star (u : Q 6) (q : Q 3) (i : Fin 3) :
    flip (point u q) (starAxis i) = point u (flip q i) := by
  simp only [point, starAxis, Function.Embedding.coeFn_mk, flip_lift_transverse, flip_bank_star]

private theorem chosen_leaf_iff {C : Finset (Q 9)} {b : Bool} {c : Q 3}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = support c)
    (u : Q 6) (i j : Fin 3) (hu : parity (point u (leaf c i)) = b) :
    point u (leaf c i) ∈ C ↔ point u (leaf c j) ∈ C := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨σ, hs⟩ := hb
  let t := u (Fin.last 5)
  let p := flip (bankWord (leaf c i) t) (starIndex j)
  obtain ⟨hp, hd, hi, hj⟩ := square_geometry c t i j hij
  change p ∉ support c at hp
  change bankDirections c p = _ at hd
  change flip p (starIndex i) = _ at hi
  change flip p (starIndex j) = _ at hj
  have he : p ∉ chosenSupport C b := by rwa [hS]
  have hdir : incoming (chosenSupport C b) p = {starIndex i, starIndex j} := by
    rw [hS, ← hd]
    ext k
    simp [bankDirections]
  have hne : starIndex i ≠ starIndex j := fun h =>
    hij (starAxis.injective (congrArg transverse h))
  have ht := bankVector_transport hr hs he hne hdir (Fin.init u)
  rw [hi, hj] at ht
  have hsign : transportSign p (starIndex i) (starIndex j) ≠ 0 := by
    intro hz
    have hsq := transportSign_sq p (starIndex i) (starIndex j)
    rw [hz, zero_pow (by decide)] at hsq
    exact zero_ne_one hsq
  have hpar (k : Fin 3) : parity (point u (leaf c k)) = !parity (point u c) := by
    rw [leaf, ← flip_point_star, parity_flip]
  have huv : parity (point u (leaf c j)) = b := by rw [hpar, ← hpar i, hu]
  have hmem (q : Q 3) (hq : parity (point u q) = b) :
      point u q ∈ C ↔ bankVector C σ b (bankWord q t) (Fin.init u) ≠ 0 := by
    change parity (lift (Fin.init u) (bankWord q t)) = b at hq
    rw [bankVector, ite_eq_left hq]
    change point u q ∈ C ↔ switchingVector C σ (point u q) ≠ 0
    by_cases hm : point u q ∈ C
    · rcases hs.1 _ hm with h | h <;> simp [switchingVector, hm, h]
    · simp [switchingVector, hm]
  rw [hmem _ hu, hmem _ huv, ht, mul_ne_zero_iff, and_iff_right hsign]

private theorem full_support {C : Finset (Q 9)} {b : Bool} {c : Q 3}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hS : chosenSupport C b = support c) {x : Q 9} (hx : x ∈ C) :
    project x ∈ star c := by
  let p := x ∘ transverse
  let u := x ∘ (fun i : Fin 5 => i.castAdd 4)
  have he : lift u p = x := lift_of_project x
  change p ∘ starIndex ∈ star c
  by_contra hn
  have hp : p ∉ support c := fun h => hn (mem_filter.mp h).2
  have hchosen (v : Q 5) (q : Q 4) (hv : lift v q ∈ C) (hpar : parity (lift v q) = b) :
      q ∈ support c := hS ▸ mem_chosenSupport_iff.mpr ⟨v, hv, hpar⟩
  have hb : parity x ≠ b := by
    intro h
    exact hp (hchosen u p (he.symm ▸ hx) (he.symm ▸ h))
  have hopen (k : Fin 9) : parity (flip x k) = b := by
    rw [parity_flip]
    cases hpv : parity x <;> cases b <;> simp_all
  have hsub : directions C x ⊆ (bankDirections c p).map transverse := by
    intro k hk
    have hmem := (mem_directions C x k).mp hk
    revert hmem
    refine Fin.addCases (m := 5) (n := 4)
      (motive := fun k => flip x k ∈ C → k ∈ (bankDirections c p).map transverse) ?_ ?_ k
    · intro i hi
      have hf := flip_lift_free u p i
      rw [he] at hf
      exact (hp (hchosen _ _ (hf ▸ hi) (hf ▸ hopen _))).elim
    · intro i hi
      change flip x (transverse i) ∈ C at hi
      have hf := flip_lift_transverse u p i
      rw [he] at hf
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
        hchosen _ _ (hf ▸ hi) (hf ▸ hopen _)⟩, rfl⟩
  have hle := card_le_card hsub
  rw [card_map, regular_directions C hr hx] at hle
  have hgeom := exterior_geometry c p hp
  omega

private def fibre (C : Finset (Q 9)) (q : Q 3) : Finset (Q 6) :=
  univ.filter fun u => point u q ∈ C

private def sectionAt (C : Finset (Q 9)) (u : Q 6) : Finset (Q 3) :=
  univ.filter fun q => point u q ∈ C

@[simp] private theorem mem_fibre {C : Finset (Q 9)} {q : Q 3} {u : Q 6} :
    u ∈ fibre C q ↔ point u q ∈ C := by simp [fibre]

@[simp] private theorem mem_sectionAt {C : Finset (Q 9)} {u : Q 6} {q : Q 3} :
    q ∈ sectionAt C u ↔ point u q ∈ C := by simp [sectionAt]

private theorem degree_split (C : Finset (Q 9)) (u : Q 6) (q : Q 3) :
    (directions C (point u q)).card =
      (directions (fibre C q) u).card + (directions (sectionAt C u) q).card := by
  let F := directions (fibre C q) u
  let T := directions (sectionAt C u) q
  have hfree (i : Fin 6) : freeAxis i ∉ T.map starAxis := by
    intro hi
    obtain ⟨j, _, hj⟩ := mem_map.mp hi
    exact free_ne_star i j hj.symm
  have hstar (j : Fin 3) : starAxis j ∉ F.map freeAxis := by
    intro hj
    obtain ⟨i, _, hi⟩ := mem_map.mp hj
    exact free_ne_star i j hi
  have hd : Disjoint (F.map freeAxis) (T.map starAxis) := by
    apply disjoint_left.mpr
    intro k hk
    obtain ⟨i, _, rfl⟩ := mem_map.mp hk
    exact hfree i
  have he : directions C (point u q) = F.map freeAxis ∪ T.map starAxis := by
    ext k
    rcases axes_cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp [F, hfree i, flip_point_free]
    · simp [T, hstar j, flip_point_star]
  rw [he, card_union_of_disjoint hd, card_map, card_map]

private theorem leaf_directions {C : Finset (Q 9)} {c : Q 3}
    (hS : ∀ x ∈ C, project x ∈ star c) (u : Q 6) (i : Fin 3) :
    directions (sectionAt C u) (leaf c i) =
      if point u c ∈ C then {i} else ∅ := by
  have he (j : Fin 3) : j ∈ directions (sectionAt C u) (leaf c i) ↔
      i = j ∧ point u c ∈ C := by
    rw [mem_directions, mem_sectionAt]
    constructor
    · intro h
      have hs := hS _ h
      rw [point_project] at hs
      have hij := (leaf_geometry c i j).mp hs
      subst j
      exact ⟨rfl, by simpa only [leaf, BalancedCriticalSpectrum.flip_flip] using h⟩
    · rintro ⟨rfl, h⟩
      simpa only [leaf, BalancedCriticalSpectrum.flip_flip] using h
  ext j
  rw [he]
  by_cases hc : point u c ∈ C <;> simp [hc, eq_comm]

private theorem mem_iff_odd_degree {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (x : Q 9) :
    x ∈ C ↔ ¬ Even (directions C x).card := by
  constructor
  · intro hx
    rw [regular_directions C hr hx]
    decide
  · intro h
    by_contra hx
    exact h (exterior_even C hr hb x hx)

private theorem leaves_iff {C : Finset (Q 9)} {b : Bool} {c : Q 3}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = support c)
    (u : Q 6) (i j : Fin 3) :
    point u (leaf c i) ∈ C ↔ point u (leaf c j) ∈ C := by
  by_cases hu : parity (point u (leaf c i)) = b
  · exact chosen_leaf_iff hr hb hS u i j hu
  have hF : directions (fibre C (leaf c i)) u = directions (fibre C (leaf c j)) u := by
    ext k
    simp only [mem_directions, mem_fibre]
    apply chosen_leaf_iff hr hb hS
    rw [← flip_point_free, parity_flip]
    cases hpv : parity (point u (leaf c i)) <;> cases b <;> simp_all
  have hdeg : (directions C (point u (leaf c i))).card =
      (directions C (point u (leaf c j))).card := by
    have hs (x : Q 9) (hx : x ∈ C) := full_support hr hS hx
    rw [degree_split, degree_split, hF, leaf_directions hs, leaf_directions hs]
    by_cases hc : point u c ∈ C <;> simp [hc]
  rw [mem_iff_odd_degree hr hb, mem_iff_odd_degree hr hb, hdeg]

private theorem card_by_fibre (C : Finset (Q 9)) (c : Q 3)
    (hS : ∀ x ∈ C, project x ∈ star c) :
    C.card = (fibre C c).card + ∑ i : Fin 3, (fibre C (leaf c i)).card := by
  calc
    _ = ∑ q ∈ star c, (C.filter fun x => project x = q).card :=
      card_eq_sum_card_fiberwise hS
    _ = ∑ q ∈ star c, (fibre C q).card := by
      apply sum_congr rfl
      intro q _
      symm
      refine card_bij (fun u _ => point u q) ?_ ?_ ?_
      · intro u hu
        exact mem_filter.mpr ⟨mem_fibre.mp hu, point_project u q⟩
      · intro _ _ _ _ he
        exact point_injective q he
      · intro x hx
        obtain ⟨hxC, hxq⟩ := mem_filter.mp hx
        have he : point (x ∘ freeAxis) q = x := hxq ▸ point_of_project x
        exact ⟨x ∘ freeAxis, mem_fibre.mpr (he.symm ▸ hxC), he⟩
    _ = _ := by
      rw [star, sum_insert, sum_image (leaf_injective c).injOn]
      exact fun h => by
        obtain ⟨i, _, hi⟩ := mem_image.mp h
        exact leaf_ne_center c i hi

/-- An actual balanced induced cubic whose chosen support is a three-leaf star
times the parallel bit has a multiple of three edges in every direction. -/
theorem three_dvd_directionEdges_of_chosenSupport {C : Finset (Q 9)} {b : Bool} (c : Q 3)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = support c) (k : Fin 9) :
    3 ∣ directionEdges C k := by
  let U := fibre C c
  let L := fibre C (leaf c 0)
  have hfull (x : Q 9) (hx : x ∈ C) := full_support hr hS hx
  have hL (i : Fin 3) : fibre C (leaf c i) = L := by
    ext u
    simp only [mem_fibre, L]
    exact leaves_iff hr hb hS u i 0
  have hcard : C.card = U.card + 3 * L.card := by
    rw [card_by_fibre C c hfull]
    simp [U, hL]
  have hcenter_deg (u : Q 6) (hu : u ∈ U ∩ L) : (directions U u).card = 0 := by
    obtain ⟨huU, huL⟩ := mem_inter.mp hu
    have ht : directions (sectionAt C u) c = univ := by
      apply eq_univ_of_forall
      intro i
      rw [mem_directions, mem_sectionAt, ← mem_fibre]
      change u ∈ fibre C (leaf c i)
      rwa [hL i]
    have hd := regular_directions C hr (mem_fibre.mp huU)
    rw [degree_split, ht, card_univ, Fintype.card_fin] at hd
    change (directions U u).card + 3 = 3 at hd
    omega
  have hleaf_deg (u : Q 6) (hu : u ∈ U ∩ L) : (directions L u).card = 2 := by
    obtain ⟨huU, huL⟩ := mem_inter.mp hu
    have hd := regular_directions C hr (mem_fibre.mp huL)
    rw [degree_split, leaf_directions hfull, ite_eq_left (mem_fibre.mp huU), card_singleton] at hd
    change (directions L u).card + 1 = 3 at hd
    omega
  have hleaf_cap (u : Q 6) (hu : u ∈ L \ U) : (directions L u).card ≤ 3 := by
    have hd := regular_directions C hr (mem_fibre.mp (mem_sdiff.mp hu).1)
    rw [degree_split] at hd
    exact (Nat.le_add_right _ _).trans_eq hd

  let E := directionEndpoints C (starAxis 0)
  have hES (x : Q 9) (hx : x ∈ E) := hfull x (mem_filter.mp hx).1
  have hcE : fibre E c = U ∩ L := by
    ext u
    simp only [mem_fibre, E, directionEndpoints, mem_filter, flip_point_star, mem_inter, U, L,
      leaf]
  have hlE (i : Fin 3) : fibre E (leaf c i) = if i = 0 then U ∩ L else ∅ := by
    ext u
    simp only [mem_fibre, E, directionEndpoints, mem_filter, flip_point_star]
    by_cases hi : i = 0
    · subst i
      simp only [ite_true, leaf, BalancedCriticalSpectrum.flip_flip, mem_inter, mem_fibre, U, L]
      exact and_comm
    · rw [ite_eq_right hi]
      refine iff_of_false (fun h => ?_) (notMem_empty _)
      have hs := hfull _ h.2
      rw [point_project] at hs
      exact hi ((leaf_geometry c i 0).mp hs)
  have hsumE : (∑ i : Fin 3, (fibre E (leaf c i)).card) = (U ∩ L).card := by
    rw [sum_eq_single 0]
    · simp [hlE]
    · intro i _ hi
      simp [hlE, hi]
    · simp
  have hedge : directionEdges C (starAxis 0) = (U ∩ L).card := by
    have he := card_by_fibre E c hES
    rw [hcE, hsumE, endpoint_card_twice C (starAxis 0)] at he
    omega
  have hIso := direction_edge_count (d := 3) C hr hb (starAxis 0)
  rw [hedge, hcard] at hIso
  have hdiv := three_dvd_inter_card U L hcenter_deg hleaf_deg hleaf_cap (by omega)
  have hk := direction_edge_count (d := 3) C hr hb k
  rw [hcard] at hk
  have hEq : directionEdges C k = (U ∩ L).card := by omega
  rwa [hEq]

/-- Red transverse banks in the lower-bit-first mask convention. -/
def redBanks : Finset (Q 4) :=
  ({1, 2, 3, 5, 6, 7, 11, 15} : Finset (Fin 16)).map cubeMask.toEmbedding

/-- The complementary blue transverse banks. -/
def blueBanks : Finset (Q 4) := univ \ redBanks

private theorem red_eq_star : redBanks = support (cubeMask 3 ∘ starIndex) := by decide

private theorem blue_eq_star : blueBanks = support (cubeMask 8 ∘ starIndex) := by decide

/-- The specified fully pure layout cannot support two balanced induced cubics
with 258 vertices in total. The hypotheses are the actual chosen-parity bank
supports of the two colour classes. -/
theorem no_fully_pure_three_leaf_star {R B : Finset (Q 9)} {b : Bool}
    (hrR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hrB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hcard : R.card + B.card = 258)
    (hR : chosenSupport R b = redBanks) (hB : chosenSupport B b = blueBanks) : False := by
  rw [red_eq_star] at hR
  rw [blue_eq_star] at hB
  obtain ⟨r, hr⟩ := three_dvd_directionEdges_of_chosenSupport _ hrR hbR hR 0
  obtain ⟨s, hs⟩ := three_dvd_directionEdges_of_chosenSupport _ hrB hbB hB 0
  have hcR := direction_edge_count (d := 3) R hrR hbR 0
  have hcB := direction_edge_count (d := 3) B hrB hbB 0
  omega

#print axioms three_dvd_directionEdges_of_chosenSupport
#print axioms no_fully_pure_three_leaf_star

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLeafStar
