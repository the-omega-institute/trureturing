/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MonochromaticProfiles
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translation and coordinate permutations reduce the pure-interior case to ten count profiles. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood
import Mathlib.Data.Fintype.Perm

/-! Count classification for the monochromatic seven-pure branch in the transverse cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MonochromaticProfiles

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip

/-- The mixed one-step neighbours of a pure pattern. -/
def mixedRow {V : Type} [DecidableEq V] (step : V → Fin 4 → V)
    (P : Finset V) (p : V) : Finset V :=
  (univ.image (step p)) \ P

/-- The pure patterns exposed to a mixed bank at or above threshold `k`. -/
def exposure {V : Type} [DecidableEq V] (step : V → Fin 4 → V)
    (P : Finset V) (d : V → ℕ) (k : ℕ) : Finset V :=
  P.filter (fun p => ∃ q ∈ mixedRow step P p, k ≤ d q)

theorem mem_exposure {V : Type} [DecidableEq V] {step : V → Fin 4 → V}
    {P : Finset V} {d : V → ℕ} {k : ℕ} {p : V} :
    p ∈ exposure step P d k ↔ p ∈ P ∧ ∃ q ∈ mixedRow step P p, k ≤ d q :=
  mem_filter

/-- Count-level consequences of cubicity, size-five exposure and the pure-sector budget. -/
structure Admissible {V : Type} [Fintype V] [DecidableEq V] (step : V → Fin 4 → V)
    (P : Finset V) (d : V → ℕ) : Prop where
  bounds : ∀ q ∈ univ \ P, 1 ≤ d q ∧ d q ≤ 5
  total : (∑ q ∈ univ \ P, d q) = 33
  rows : ∀ p ∈ P, (mixedRow step P p).card ≠ 1 ∧
    ((mixedRow step P p).card = 2 →
      ∀ q ∈ mixedRow step P p, ∀ r ∈ mixedRow step P p, d q = d r)
  five : (exposure step P d 5).card ≤ 1
  budget : (exposure step P d 4).card + (exposure step P d 5).card ≤ 3

/-- A point appearing in exactly one adjacent bank would violate the pure-row
condition. With two mixed neighbours, their banks are equal as sets. -/
theorem rows_of_no_singleton {V F : Type} [Fintype V] [DecidableEq V] [DecidableEq F]
    (step : V → Fin 4 → V) (P : Finset V) (bank : V → Finset F)
    (hpos : ∀ q ∈ univ \ P, (bank q).Nonempty)
    (hnone : ∀ p ∈ P, ∀ x : F,
      ((mixedRow step P p).filter (fun q => x ∈ bank q)).card ≠ 1) :
    ∀ p ∈ P, (mixedRow step P p).card ≠ 1 ∧
      ((mixedRow step P p).card = 2 →
        ∀ q ∈ mixedRow step P p, ∀ r ∈ mixedRow step P p, (bank q).card = (bank r).card) := by
  intro p hp
  let R := mixedRow step P p
  change R.card ≠ 1 ∧ (R.card = 2 →
    ∀ q ∈ R, ∀ r ∈ R, (bank q).card = (bank r).card)
  have hR (q : V) (hq : q ∈ R) : q ∈ univ \ P :=
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hq).2⟩
  refine ⟨?_, ?_⟩
  · intro h1
    obtain ⟨q, he⟩ := card_eq_one.mp h1
    obtain ⟨x, hx⟩ := hpos q (hR q (by simp [he]))
    exact hnone p hp x (by change (R.filter _).card = 1; simp [he, filter_singleton, hx])
  · intro h2 q hq r hr
    by_cases eq : q = r
    · simp [eq]
    have hpair : R = {q,r} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hr))
      rw [h2, card_pair eq]
    congr 1
    ext x
    constructor
    · intro hqx
      by_contra hrx
      exact hnone p hp x (by change (R.filter _).card = 1; simp [hpair, filter_insert, filter_singleton, hqx, hrx])
    · intro hrx
      by_contra hqx
      exact hnone p hp x (by change (R.filter _).card = 1; simp [hpair, filter_insert, filter_singleton, hqx, hrx])

/-- A mask uses the four bits in coordinate order, with bit zero denoting axis 1. -/
abbrev Mask := Fin 16

def maskFlip (p : Mask) (i : Fin 4) : Mask :=
  Fin.ofNat 16 (p.val ^^^ (2 ^ i.val))

def star : Finset Mask := {0, 1, 2, 4, 8}

def pure (a b : Mask) : Finset Mask := insert a (insert b star)

/-- Mixed patterns in increasing mask order. -/
def mixedList (a b : Mask) : List Mask :=
  (List.finRange 16).filter (fun q => decide (q ∉ pure a b))

private theorem mixedList_nodup (a b : Mask) : (mixedList a b).Nodup :=
  (List.nodup_finRange 16).filter _

private theorem mixedList_toFinset (a b : Mask) :
    (mixedList a b).toFinset = univ \ pure a b := by
  ext q
  simp [mixedList]

private theorem profile_sum (a b : Mask) (d : Mask → ℕ) :
    ((mixedList a b).map d).sum = ∑ q ∈ univ \ pure a b, d q := by
  rw [← mixedList_toFinset]
  exact (List.sum_toFinset _ (mixedList_nodup a b)).symm

/-- The literal count profiles in increasing mixed-mask order. The empty lists
record the two singleton obstructions and the impossible pair of triples. -/
def profileTable (a b : Mask) : List (List ℕ) :=
  if (a,b) = (3,12) then
    [[3,3,5,3,3,5,4,4,3], [3,3,5,3,3,5,3,3,5], [3,3,4,3,3,4,5,5,3],
     [3,3,4,3,3,4,4,4,5], [3,3,3,3,3,3,5,5,5]]
  else if (a,b) = (3,13) then
    [[3,3,5,3,3,5,3,5,3], [3,3,5,3,3,5,3,4,4], [3,3,5,3,3,5,2,5,4],
     [3,3,4,3,3,4,3,5,5]]
  else if (a,b) = (3,15) then [[3,3,4,3,3,4,3,5,5]]
  else if (a,b) = (7,15) then [[3,3,3,3,3,5,3,5,5]]
  else []

/-- The seven unordered pair shapes under coordinate permutations. -/
def representatives : Finset (Mask × Mask) :=
  {(3,5), (3,12), (3,7), (3,13), (3,15), (7,11), (7,15)}

private def allowedExposures (P : Finset Mask) : Finset (Finset Mask × Finset Mask) :=
  (P.powerset.filter fun H => H.card ≤ 3).biUnion fun H =>
    (H.powerset.filter fun K => K.card ≤ 1 ∧ H.card + K.card ≤ 3).image fun K => (H,K)

private def cap (P H K : Finset Mask) (q : Mask) : ℕ :=
  let R := P.filter (fun p => q ∈ mixedRow maskFlip P p)
  if R ⊆ K then 5 else if R ⊆ H then 4 else 3

/-- Take an exact deficit from the total capacity, keeping each bank nonempty. -/
private def spend : List ℕ → ℕ → List (List ℕ)
  | [], t => if t = 0 then [[]] else []
  | c :: cs, t => ((List.range (min (c-1) t + 1)).flatMap fun s =>
      (spend cs (t-s)).map fun ds => (c-s) :: ds)

private theorem mem_spend {ds cs : List ℕ} (h : List.Forall₂ (fun d c => 1 ≤ d ∧ d ≤ c) ds cs) :
    ds ∈ spend cs (cs.sum - ds.sum) := by
  have hsum : ∀ {xs ys : List ℕ},
      List.Forall₂ (fun d c => 1 ≤ d ∧ d ≤ c) xs ys → xs.sum ≤ ys.sum := by
    intro xs ys hxy
    induction hxy with
    | nil => simp
    | cons hc _ ih => simp only [List.sum_cons]; omega
  induction h with
  | nil => simp [spend]
  | @cons d c ds cs hd hrest ih =>
    have htail := hsum hrest
    simp only [List.sum_cons, spend, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨c-d, by omega, ds, ?_, by congr 1; omega⟩
    convert ih using 2
    omega

private def readCounts (a b : Mask) (ds : List ℕ) (q : Mask) : ℕ :=
  ds[(mixedList a b).idxOf q]?.getD 0

private theorem readCounts_map (a b : Mask) (d : Mask → ℕ) {q : Mask}
    (hq : q ∉ pure a b) : readCounts a b ((mixedList a b).map d) q = d q := by
  have hm : q ∈ mixedList a b := by simp [mixedList, hq]
  simp [readCounts, List.getElem?_map, List.getElem?_idxOf hm]

private def rowCondition (P : Finset Mask) (d : Mask → ℕ) : Prop :=
  ∀ p ∈ P, (mixedRow maskFlip P p).card ≠ 1 ∧
    ((mixedRow maskFlip P p).card = 2 →
      ∀ q ∈ mixedRow maskFlip P p, ∀ r ∈ mixedRow maskFlip P p, d q = d r)

private instance (P : Finset Mask) (d : Mask → ℕ) : Decidable (rowCondition P d) := by
  unfold rowCondition
  infer_instance

private def candidates (a b : Mask) : Finset (List ℕ) :=
  let P := pure a b
  let M := mixedList a b
  ((allowedExposures P).biUnion fun (H,K) =>
    let cs := M.map (cap P H K)
    if 33 ≤ cs.sum then (spend cs (cs.sum-33)).toFinset else ∅).filter
      (fun ds => rowCondition P (readCounts a b ds))

private theorem subset_allowed {a b : Mask} {d : Mask → ℕ}
    (h : Admissible maskFlip (pure a b) d) :
    (exposure maskFlip (pure a b) d 4, exposure maskFlip (pure a b) d 5) ∈
      allowedExposures (pure a b) := by
  let H := exposure maskFlip (pure a b) d 4
  let K := exposure maskFlip (pure a b) d 5
  have hsub : K ⊆ H := by
    intro p hp
    obtain ⟨hp, q, hq, hk⟩ := mem_exposure.mp hp
    exact mem_exposure.mpr ⟨hp, q, hq, by omega⟩
  have hb := h.budget
  exact mem_biUnion.mpr ⟨H, mem_filter.mpr ⟨mem_powerset.mpr (fun p hp => (mem_exposure.mp hp).1), by
    change H.card + K.card ≤ 3 at hb
    omega⟩, mem_image.mpr ⟨K, mem_filter.mpr ⟨mem_powerset.mpr hsub, h.five, h.budget⟩, rfl⟩⟩

private theorem le_cap {a b : Mask} {d : Mask → ℕ}
    (h : Admissible maskFlip (pure a b) d) {q : Mask} (hq : q ∈ univ \ pure a b) :
    d q ≤ cap (pure a b) (exposure maskFlip (pure a b) d 4)
      (exposure maskFlip (pure a b) d 5) q := by
  have h5 := (h.bounds q hq).2
  dsimp only [cap]
  split
  · exact h5
  next hn =>
    have hlt : d q < 5 := by
      by_contra! hk
      apply hn
      intro p hp
      obtain ⟨hp, hrow⟩ := mem_filter.mp hp
      exact mem_exposure.mpr ⟨hp, q, hrow, hk⟩
    split
    · omega
    next hn =>
      have hlt4 : d q < 4 := by
        by_contra! hk
        apply hn
        intro p hp
        obtain ⟨hp, hrow⟩ := mem_filter.mp hp
        exact mem_exposure.mpr ⟨hp, q, hrow, hk⟩
      omega

private theorem candidate_complete {a b : Mask} {d : Mask → ℕ}
    (h : Admissible maskFlip (pure a b) d) : (mixedList a b).map d ∈ candidates a b := by
  let H := exposure maskFlip (pure a b) d 4
  let K := exposure maskFlip (pure a b) d 5
  let cs := (mixedList a b).map (cap (pure a b) H K)
  have hbound : ∀ q ∈ mixedList a b, 1 ≤ d q ∧ d q ≤ cap (pure a b) H K q := by
    intro q hq
    have hq' : q ∈ univ \ pure a b := by rw [← mixedList_toFinset]; simpa using hq
    exact ⟨(h.bounds q hq').1, le_cap h hq'⟩
  have hs := profile_sum a b d |>.trans h.total
  have hcap : 33 ≤ cs.sum := by
    rw [← hs]
    rw [profile_sum, show cs.sum = ∑ q ∈ univ \ pure a b, cap (pure a b) H K q from
      profile_sum a b _]
    exact Finset.sum_le_sum (fun q hq => le_cap h hq)
  have hrel : List.Forall₂ (fun d c => 1 ≤ d ∧ d ≤ c) ((mixedList a b).map d) cs := by
    simpa only [cs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using hbound
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨(H,K), subset_allowed h, ?_⟩, ?_⟩
  · change _ ∈ if 33 ≤ cs.sum then (spend cs (cs.sum-33)).toFinset else ∅
    simpa only [ite_eq_left hcap, List.mem_toFinset, hs] using mem_spend hrel
  · intro p hp
    refine ⟨(h.rows p hp).1, fun hc q hq r hr => ?_⟩
    rw [readCounts_map a b d (mem_sdiff.mp hq).2, readCounts_map a b d (mem_sdiff.mp hr).2]
    exact (h.rows p hp).2 hc q hq r hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem reflected_table :
    ∀ ab ∈ representatives, candidates ab.1 ab.2 = (profileTable ab.1 ab.2).toFinset := by
  intro ab hab
  simp only [representatives, mem_insert, mem_singleton] at hab
  rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The normalized count classification. An empty table means the shape is impossible. -/
theorem normalized_classification {a b : Mask} (hab : (a,b) ∈ representatives) (d : Mask → ℕ)
    (h : Admissible maskFlip (pure a b) d) :
    (mixedList a b).map d ∈ profileTable a b := by
  have hc := candidate_complete h
  rw [reflected_table (a,b) hab] at hc
  exact List.mem_toFinset.mp hc

private instance (P : Finset Mask) (d : Mask → ℕ) : Decidable (Admissible maskFlip P d) :=
  decidable_of_iff
    ((∀ q ∈ univ \ P, 1 ≤ d q ∧ d q ≤ 5) ∧
      (∑ q ∈ univ \ P, d q) = 33 ∧ rowCondition P d ∧
      (exposure maskFlip P d 5).card ≤ 1 ∧
      (exposure maskFlip P d 4).card + (exposure maskFlip P d 5).card ≤ 3)
    ⟨fun ⟨hb, ht, hr, h5, he⟩ => ⟨hb, ht, hr, h5, he⟩,
     fun h => ⟨h.bounds, h.total, h.rows, h.five, h.budget⟩⟩

set_option maxRecDepth 4096 in
private theorem reflected_witnesses :
    ∀ ab ∈ representatives, ∀ ds ∈ (profileTable ab.1 ab.2).toFinset,
      let d := readCounts ab.1 ab.2 ds
      Admissible maskFlip (pure ab.1 ab.2) d ∧ (mixedList ab.1 ab.2).map d = ds := by
  intro ab hab ds hd
  simp only [representatives, mem_insert, mem_singleton] at hab
  rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [profileTable] at hd
  all_goals (repeat' first | subst ds | rcases hd with hd | hd)
  all_goals decide

/-- Every listed profile satisfies the count constraints on its normalized shape. -/
theorem normalized_classification_iff {a b : Mask} (hab : (a,b) ∈ representatives)
    (ds : List ℕ) :
    ds ∈ profileTable a b ↔
      ∃ d : Mask → ℕ, Admissible maskFlip (pure a b) d ∧ (mixedList a b).map d = ds := by
  refine ⟨fun hm => ⟨readCounts a b ds, reflected_witnesses (a,b) hab ds
    (List.mem_toFinset.mpr hm)⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact normalized_classification hab d hd

private def decode (a : Mask) : Q 4 := fun i => a.val.testBit i.val

private def encode (x : Q 4) : Mask :=
  Fin.ofNat 16 ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0))

/-- Conversion between masks and the transverse words in the Q9 consumer. -/
def cubeMask : Mask ≃ Q 4 where
  toFun := decode
  invFun := encode
  left_inv := show ∀ a : Mask, encode (decode a) = a by decide
  right_inv := show ∀ x : Q 4, decode (encode x) = x by decide

private theorem decode_flip :
    ∀ (a : Mask) (i : Fin 4), cubeMask (maskFlip a i) = flip (cubeMask a) i := by
  decide

private theorem encode_flip (x : Q 4) (i : Fin 4) :
    cubeMask.symm (flip x i) = maskFlip (cubeMask.symm x) i := by
  apply cubeMask.injective
  simp [decode_flip]

open private translate translate_translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction

private def translation (z : Q 4) : Q 4 ≃ Q 4 :=
  ⟨translate z, translate z, translate_translate z, translate_translate z⟩

private def permute (σ : Equiv.Perm (Fin 4)) : Q 4 ≃ Q 4 where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem permute_flip (σ : Equiv.Perm (Fin 4)) (x : Q 4) (i : Fin 4) :
    permute σ (flip x i) = flip (permute σ x) (σ i) := by
  funext j
  by_cases h : j = σ i
  · subst j
    simp [permute, BalancedCriticalSpectrum.flip]
  · have hj : σ.symm j ≠ i := fun he => h (by simpa using congrArg σ he)
    simp [permute, BalancedCriticalSpectrum.flip, h, hj]

private def relabel (σ : Equiv.Perm (Fin 4)) : Mask ≃ Mask :=
  (cubeMask.trans (permute σ)).trans cubeMask.symm

private theorem relabel_flip (σ : Equiv.Perm (Fin 4)) (a : Mask) (i : Fin 4) :
    relabel σ (maskFlip a i) = maskFlip (relabel σ a) (σ i) := by
  simp only [relabel, Equiv.trans_apply, decode_flip, permute_flip, encode_flip]

private theorem relabel_zero (σ : Equiv.Perm (Fin 4)) : relabel σ 0 = 0 := by
  apply cubeMask.injective
  change cubeMask (cubeMask.symm (permute σ (cubeMask 0))) = cubeMask 0
  rw [Equiv.apply_symm_apply]
  funext j
  change (0 : ℕ).testBit (σ.symm j).val = (0 : ℕ).testBit j.val
  simp

private theorem star_eq : star = insert 0 (univ.image (maskFlip 0)) := by decide

private theorem relabel_star (σ : Equiv.Perm (Fin 4)) :
    star.map (relabel σ).toEmbedding = star := by
  rw [star_eq, map_insert]
  apply congrArg₂ insert (relabel_zero σ)
  ext x
  simp only [mem_map, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨σ i, by simp [relabel_flip, relabel_zero]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨maskFlip 0 (σ.symm i), ⟨σ.symm i, rfl⟩, by simp [relabel_flip, relabel_zero]⟩

private def permutesToRepresentative (a b : Mask) (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide ((relabel σ a, relabel σ b) ∈ representatives ∨
    (relabel σ b, relabel σ a) ∈ representatives)

private def hasRepresentative (a b : Mask) : Bool :=
  (permsOfList (List.finRange 4)).any (permutesToRepresentative a b)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem covered :
    ∀ a b : Mask, a ∉ star → b ∉ star → a < b → hasRepresentative a b = true := by
  intro a
  fin_cases a <;> decide

private theorem orbit_cover (a b : Mask) (ha : a ∉ star) (hb : b ∉ star) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4),
      (relabel σ a, relabel σ b) ∈ representatives ∨
      (relabel σ b, relabel σ a) ∈ representatives := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨σ, _, hσ⟩ := List.any_eq_true.mp (covered a b ha hb hlt)
    exact ⟨σ, of_decide_eq_true hσ⟩
  · obtain ⟨σ, _, hσ⟩ := List.any_eq_true.mp (covered b a hb ha hgt)
    exact ⟨σ, (of_decide_eq_true hσ).symm⟩

private theorem transport {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {step : V → Fin 4 → V} {step' : W → Fin 4 → W} (e : V ≃ W)
    (σ : Equiv.Perm (Fin 4)) (he : ∀ p i, e (step p i) = step' (e p) (σ i))
    {P : Finset V} {d : V → ℕ} (h : Admissible step P d) :
    Admissible step' (P.map e.toEmbedding) (d ∘ e.symm) := by
  have hm : (univ \ P).map e.toEmbedding = univ \ P.map e.toEmbedding := by
    rw [Finset.map_sdiff, map_univ_equiv]
  have hr (p : V) : (mixedRow step P p).map e.toEmbedding =
      mixedRow step' (P.map e.toEmbedding) (e p) := by
    rw [mixedRow, mixedRow, Finset.map_sdiff]
    congr 1
    ext q
    simp only [mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, he p i |>.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨step p (σ.symm i), ⟨σ.symm i, rfl⟩, by
        change e (step p (σ.symm i)) = _
        rw [he, σ.apply_symm_apply]⟩
  have hx (k : ℕ) : (exposure step P d k).map e.toEmbedding =
      exposure step' (P.map e.toEmbedding) (d ∘ e.symm) k := by
    ext p
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [mem_map_equiv, e.symm_apply_apply, mem_exposure, mem_exposure,
        mem_map_equiv, e.symm_apply_apply, ← hr]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨q, hq, hk⟩
      exact ⟨e q, mem_map_of_mem _ hq, by simpa using hk⟩
    · rintro ⟨q, hq, hk⟩
      exact ⟨e.symm q, mem_map_equiv.mp hq, hk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [← hm] at hq
    exact h.bounds _ (mem_map_equiv.mp hq)
  · rw [← hm, sum_map]
    simpa using h.total
  · intro p hp
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [← hr, card_map]
    rw [mem_map_equiv, e.symm_apply_apply] at hp
    exact ⟨(h.rows p hp).1,
      fun hc q hq r hr' => (h.rows p hp).2 hc _ (mem_map_equiv.mp hq) _ (mem_map_equiv.mp hr')⟩
  · rw [← hx 5, card_map]
    exact h.five
  · rw [← hx 4, ← hx 5, card_map, card_map]
    exact h.budget

/-- Translate the pure interior to zero and relabel the four transverse axes. -/
def normalizeAt (z : Q 4) (σ : Equiv.Perm (Fin 4)) : Q 4 ≃ Mask :=
  (translation z |>.trans cubeMask.symm).trans (relabel σ)

open Classical in
/-- The normalized pure patterns and the count profile of the complementary banks. -/
def HasProfile (P : Finset (Q 4)) (d : Q 4 → ℕ) (z : Q 4) : Prop :=
    ∃ (σ : Equiv.Perm (Fin 4)) (a b : Mask),
      let e := normalizeAt z σ
      (a,b) ∈ representatives ∧ P.map e.toEmbedding = pure a b ∧
        (mixedList a b).map (d ∘ e.symm) ∈ profileTable a b

/-- The seven pure patterns and all nine counts after translation and a coordinate permutation. -/
theorem transverse_classification (P : Finset (Q 4)) (d : Q 4 → ℕ) (z : Q 4)
    (hP : P.card = 7) (hz : z ∈ P) (hz' : ∀ i, flip z i ∈ P)
    (h : Admissible flip P d) :
    HasProfile P d z := by
  let e₀ := (translation z).trans cubeMask.symm
  have he₀ (p : Q 4) (i : Fin 4) : e₀ (flip p i) = maskFlip (e₀ p) i := by
    change cubeMask.symm (translate z (flip p i)) = _
    rw [translate_flip, encode_flip]
    rfl
  have hz₀ : e₀ z = 0 := by
    apply cubeMask.injective
    change cubeMask (cubeMask.symm (translate z z)) = cubeMask 0
    rw [Equiv.apply_symm_apply]
    funext i
    change Bool.xor (z i) (z i) = (0 : ℕ).testBit i.val
    cases z i <;> simp
  let S := P.map e₀.toEmbedding
  have hstar : star ⊆ S := by
    rw [star_eq]
    apply insert_subset
    · exact hz₀ ▸ mem_map_of_mem _ hz
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      have hi := mem_map_of_mem e₀.toEmbedding (hz' i)
      change e₀ (flip z i) ∈ S at hi
      rwa [he₀, hz₀] at hi
  have htwo : (S \ star).card = 2 := by
    rw [card_sdiff_of_subset hstar, show S.card = 7 by simpa [S] using hP,
        show star.card = 5 by decide]
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp htwo
  have ha : a ∈ S \ star := by simp [hpair]
  have hb : b ∈ S \ star := by simp [hpair]
  have hS : S = pure a b := by
    rw [← sdiff_union_of_subset hstar, hpair]
    simp [pure]
  obtain ⟨σ, hσ⟩ := orbit_cover a b (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 hab
  let e := normalizeAt z σ
  have he (p : Q 4) (i : Fin 4) : e (flip p i) = maskFlip (e p) (σ i) := by
    change relabel σ (e₀ (flip p i)) = _
    rw [he₀, relabel_flip]
    rfl
  have hPn : P.map e.toEmbedding = pure (relabel σ a) (relabel σ b) := by
    change (P.map (e₀.toEmbedding.trans (relabel σ).toEmbedding)) = _
    rw [← map_map, show P.map e₀.toEmbedding = S from rfl, hS]
    simp [pure, relabel_star]
  have hAd := transport e σ he h
  rcases hσ with hσ | hσ
  · exact ⟨σ, relabel σ a, relabel σ b, hσ, hPn, normalized_classification hσ _ (hPn ▸ hAd)⟩
  · have hPn' : P.map e.toEmbedding = pure (relabel σ b) (relabel σ a) :=
      hPn.trans (insert_comm _ _ _)
    exact ⟨σ, relabel σ b, relabel σ a, hσ, hPn', normalized_classification hσ _ (hPn' ▸ hAd)⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MonochromaticProfiles
