/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon
   generality: G
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.Basic]
   utility: kind=checker; basis=consumer=D5/S3/Arith/FiniteFields/ProjectiveSidon17.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon17.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon17.result
   digest: Affine normalization and finite certificates for projective 2-Sidon sets. -/

import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! # Projective 2-Sidon sets in the affine line

An admissible equation has nonzero discriminant and counts its solutions as
unordered pairs of distinct elements. A nonzero affine change of coordinates
preserves the projective 2-Sidon property. For upper bounds, it suffices to
reject sets of the target size containing zero and one by finding a matching of
three solution pairs. For lower bounds, a witness is checked against all
coefficient triples with leading nonzero coefficient one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon

variable {F : Type*} [Field F] [DecidableEq F]

/-- The symmetric affine equation evaluated on an ordered representative of a pair. -/
def equation (a b c u v : F) : F :=
  a * u * v + b * (u + v) + c

/-- The two-element subsets of `s` solving the equation with coefficients `a`, `b`, `c`. -/
noncomputable def solutionPairs (s : Finset F) (a b c : F) : Finset (Finset F) := by
  classical
  exact (s.powersetCard 2).filter fun t =>
    ∃ u v : F, u ≠ v ∧ t = {u, v} ∧ equation a b c u v = 0

private noncomputable def unorderedPairCount (s : Finset F) (a b c : F) : ℕ :=
  (solutionPairs s a b c).card

/-- For each admissible projective coefficient triple, at most two two-element subsets
solve the equation. Nonzero scaling preserves both admissibility and the solutions. -/
def IsProjectiveTwoSidon (s : Finset F) : Prop :=
  ∀ a b c : F, b ^ 2 - a * c ≠ 0 → unorderedPairCount s a b c ≤ 2

theorem mem_solutionPairs {s t : Finset F} {a b c : F} :
    t ∈ solutionPairs s a b c ↔
      ∃ u v : F, u ∈ s ∧ v ∈ s ∧ u ≠ v ∧ t = {u, v} ∧ equation a b c u v = 0 := by
  classical
  unfold solutionPairs
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨ht, u, v, hne, rfl, heq⟩
    have hsub := (Finset.mem_powersetCard.mp ht).1
    exact ⟨u, v, hsub (by simp), hsub (by simp), hne, rfl, heq⟩
  · rintro ⟨u, v, hu, hv, hne, rfl, heq⟩
    have hsub : ({u, v} : Finset F) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
    exact ⟨Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hne⟩, u, v, hne, rfl, heq⟩

private theorem sidon_of_subset {s t : Finset F} (hst : t ⊆ s)
    (hs : IsProjectiveTwoSidon s) : IsProjectiveTwoSidon t := by
  intro a b c hd
  have hsub : solutionPairs t a b c ⊆ solutionPairs s a b c := by
    intro p hp
    obtain ⟨u, v, hu, hv, hne, he, hz⟩ := mem_solutionPairs.mp hp
    exact mem_solutionPairs.mpr ⟨u, v, hst hu, hst hv, hne, he, hz⟩
  exact (Finset.card_le_card hsub).trans (hs a b c hd)

private def affine (r d : F) (hd : d ≠ 0) : F ↪ F :=
  ⟨fun x => r + d * x, by
    intro x y h
    exact mul_left_cancel₀ hd (add_left_cancel h)⟩

private theorem sidon_map_affine {s : Finset F} (hs : IsProjectiveTwoSidon s)
    (r d : F) (hd : d ≠ 0) : IsProjectiveTwoSidon (s.map (affine r d hd)) := by
  intro a b c hdisc
  let f := affine r d hd
  let a' := a * d ^ 2
  let b' := (a * r + b) * d
  let c' := a * r ^ 2 + 2 * b * r + c
  have hform (x y : F) : equation a b c (f x) (f y) = equation a' b' c' x y := by
    change equation a b c (r + d * x) (r + d * y) =
      equation (a * d ^ 2) ((a * r + b) * d) (a * r ^ 2 + 2 * b * r + c) x y
    unfold equation
    ring
  have hdisc' : b' ^ 2 - a' * c' ≠ 0 := by
    have h : b' ^ 2 - a' * c' = d ^ 2 * (b ^ 2 - a * c) := by
      dsimp [a', b', c']
      ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 hd) hdisc
  let lift : Finset F ↪ Finset F := ⟨Finset.map f, Finset.map_injective f⟩
  have hsub : solutionPairs (s.map f) a b c ⊆ (solutionPairs s a' b' c').map lift := by
    intro t ht
    obtain ⟨u, v, hu, hv, hne, rfl, hz⟩ := mem_solutionPairs.mp ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_map.mpr
      ⟨{x, y}, mem_solutionPairs.mpr ⟨x, y, hx, hy, ?_, rfl, ?_⟩, ?_⟩
    · exact fun h => hne (congrArg f h)
    · exact (hform x y).symm.trans hz
    · change ({x, y} : Finset F).map f = {f x, f y}
      simp only [Finset.map_insert, Finset.map_singleton]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  exact hle.trans (hs a' b' c' hdisc')

omit [DecidableEq F] in
theorem equation_comm (a b c u v : F) : equation a b c u v = equation a b c v u := by
  unfold equation
  ring

private abbrev Edge (F : Type*) := F × F
private abbrev Matching (F : Type*) := Edge F × Edge F × Edge F

-- Pair the first element with each of the other five in turn.
private def matchings : List F → List (Matching F)
  | [u, v, w, x, y, z] =>
    [((u, v), (w, x), (y, z)), ((u, v), (w, y), (x, z)), ((u, v), (w, z), (x, y)),
     ((u, w), (v, x), (y, z)), ((u, w), (v, y), (x, z)), ((u, w), (v, z), (x, y)),
     ((u, x), (v, w), (y, z)), ((u, x), (v, y), (w, z)), ((u, x), (v, z), (w, y)),
     ((u, y), (v, w), (x, z)), ((u, y), (v, x), (w, z)), ((u, y), (v, z), (w, x)),
     ((u, z), (v, w), (x, y)), ((u, z), (v, x), (w, y)), ((u, z), (v, y), (w, x))]
  | _ => []

-- The cross product of the two rows (uv, u+v, 1) proposes the coefficients.
private def coefficients (p q : Edge F) : F × F × F :=
  let pp := p.1 * p.2
  let ps := p.1 + p.2
  let qp := q.1 * q.2
  let qs := q.1 + q.2
  (ps - qs, qp - pp, pp * qs - qp * ps)

private def pairFinsets (edges : List (Edge F)) : Finset (Finset F) :=
  (edges.map fun p => ({p.1, p.2} : Finset F)).toFinset

private def checkPairs (s : List F) (a b c : F) (edges : List (Edge F)) : Bool :=
  edges.all (fun p => decide (equation a b c p.1 p.2 = 0 ∧ p.1 ≠ p.2 ∧
    p.1 ∈ s ∧ p.2 ∈ s)) &&
    (decide (b ^ 2 - a * c ≠ 0) && decide (2 < (pairFinsets edges).card))

private theorem checkPairs_sound (s : List F) (a b c : F) (edges : List (Edge F))
    (h : checkPairs s a b c edges = true) :
    b ^ 2 - a * c ≠ 0 ∧ 2 < unorderedPairCount s.toFinset a b c := by
  unfold checkPairs at h
  obtain ⟨hedges, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hdisc, hcard⟩ := Bool.and_eq_true_iff.mp hrest
  have hsub : pairFinsets edges ⊆ solutionPairs s.toFinset a b c := by
    intro t ht
    rw [pairFinsets, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨hz, hne, hu, hv⟩ := of_decide_eq_true (List.all_eq_true.mp hedges p hp)
    exact mem_solutionPairs.mpr
      ⟨p.1, p.2, List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv, hne, rfl, hz⟩
  exact ⟨of_decide_eq_true hdisc, lt_of_lt_of_le (of_decide_eq_true hcard)
    (Finset.card_le_card hsub)⟩

private def checkMatching (s : List F) (m : Matching F) : Bool :=
  let (p, q, r) := m
  let k := coefficients p q
  checkPairs s k.1 k.2.1 k.2.2 [r, p, q]

private def reflect (s : List F) : Bool :=
  (matchings s).any (checkMatching s)

private theorem reflect_sound (s : List F) (h : reflect s = true) :
    ∃ a b c : F, b ^ 2 - a * c ≠ 0 ∧ 2 < unorderedPairCount s.toFinset a b c := by
  unfold reflect at h
  obtain ⟨⟨p, q, r⟩, _, hm⟩ := List.any_eq_true.mp h
  let k := coefficients p q
  change checkPairs s k.1 k.2.1 k.2.2 [r, p, q] = true at hm
  exact ⟨k.1, k.2.1, k.2.2, checkPairs_sound s _ _ _ _ hm⟩

/-- Search the six-element sublists for three distinct pairs solving an admissible equation. -/
def rejects (s : List F) : Bool :=
  (s.sublistsLen 6).any reflect

private theorem rejects_sound (s : List F) (h : rejects s = true) :
    ¬ IsProjectiveTwoSidon s.toFinset := by
  obtain ⟨t, ht, hchecked⟩ := List.any_eq_true.mp h
  have hsub : t.toFinset ⊆ s.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr ((List.mem_sublistsLen.mp ht).1.subset (List.mem_toFinset.mp hx))
  obtain ⟨a, b, c, hd, hbad⟩ := reflect_sound t hchecked
  intro hs
  exact (not_lt_of_ge (sidon_of_subset hsub hs a b c hd)) hbad

private theorem normalized_obstruction [Fintype F] (remaining : List F) (n : ℕ)
    (remaining_univ : (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val)
    (certificate_valid : ((remaining.sublistsLen n).all fun l => rejects (0 :: 1 :: l)) = true)
    (s : Finset F) (hs : s.card = n + 2)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) : ¬ IsProjectiveTwoSidon s := by
  let t := (s.erase 0).erase 1
  have h1' : (1 : F) ∈ s.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1⟩
  have hc : t.card = n := by
    dsimp [t]
    rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0, hs]
    omega
  have hsub : t ⊆ ((Finset.univ : Finset F).erase 0).erase 1 :=
    Finset.erase_subset_erase 1 (Finset.erase_subset_erase 0 (Finset.subset_univ s))
  have h : t.val ∈ (remaining : Multiset F).powersetCard n := by
    rw [remaining_univ]
    exact Multiset.mem_powersetCard.mpr ⟨Finset.val_le_iff.mpr hsub, hc⟩
  rw [Multiset.powersetCard_coe, Multiset.mem_coe, List.mem_map] at h
  obtain ⟨l, hl, hlt⟩ := h
  have htl : l.toFinset = t := by
    apply Finset.val_injective
    change ((l : Multiset F).toFinset).val = t.val
    rw [hlt, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr t.nodup]
  have he : (0 :: 1 :: l).toFinset = s := by
    rw [List.toFinset_cons, List.toFinset_cons, htl]
    dsimp [t]
    rw [Finset.insert_erase h1', Finset.insert_erase h0]
  rw [← he]
  exact rejects_sound _ (List.all_eq_true.mp certificate_valid l hl)

/-- A matching certificate for normalized sets with `n` elements besides zero and one
bounds every projective 2-Sidon set by `n + 1`. -/
theorem card_le_of_certificate [Fintype F] (remaining : List F) (n : ℕ)
    (remaining_univ : (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val)
    (certificate_valid : ((remaining.sublistsLen n).all fun l => rejects (0 :: 1 :: l)) = true)
    (s : Finset F) (hs : IsProjectiveTwoSidon s) : s.card ≤ n + 1 := by
  by_contra h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show n + 2 ≤ s.card by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let d : F := (y - x)⁻¹
  have hd : d ≠ 0 := inv_ne_zero hyx
  let r : F := -(d * x)
  let f := affine r d hd
  have h0 : (0 : F) ∈ t.map f := Finset.mem_map.mpr ⟨x, hx, by
    change -(d * x) + d * x = 0
    simp⟩
  have h1 : (1 : F) ∈ t.map f := Finset.mem_map.mpr ⟨y, hy, by
    change -(d * x) + d * y = 1
    calc
      _ = d * (y - x) := by ring
      _ = 1 := inv_mul_cancel₀ hyx⟩
  have hcard : (t.map f).card = n + 2 := (Finset.card_map f).trans htc
  exact normalized_obstruction remaining n remaining_univ certificate_valid (t.map f) hcard h0 h1
    (sidon_map_affine (sidon_of_subset hts hs) r d hd)

-- Enumerate pairs of positions in increasing order.
private def edges : List F → List (Edge F)
  | [] => []
  | u :: rest => (rest.map fun v => (u, v)) ++ edges rest

omit [Field F] [DecidableEq F] in
private theorem edges_cover {s : List F} {u v : F} (hu : u ∈ s) (hv : v ∈ s)
    (hne : u ≠ v) : (u, v) ∈ edges s ∨ (v, u) ∈ edges s := by
  induction s with
  | nil => simp at hu
  | cons x rest ih =>
    simp only [List.mem_cons] at hu hv
    simp only [edges, List.mem_append]
    rcases hu with rfl | hu
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hv.resolve_left hne.symm, rfl⟩))
    · rcases hv with rfl | hv
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨u, hu, rfl⟩))
      · rcases ih hu hv with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

private def countedPairs (s : List F) (a b c : F) : Finset (Finset F) :=
  pairFinsets ((edges s).filter fun p => decide (equation a b c p.1 p.2 = 0))

private theorem solutionPairs_subset_countedPairs (s : List F) (a b c : F) :
    solutionPairs s.toFinset a b c ⊆ countedPairs s a b c := by
  intro t ht
  obtain ⟨u, v, hu, hv, hne, rfl, heq⟩ := mem_solutionPairs.mp ht
  rcases edges_cover (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hne with h | h
  · exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(u, v), List.mem_filter.mpr ⟨h, decide_eq_true heq⟩, rfl⟩)
  · have heq' := (equation_comm a b c v u).trans heq
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(v, u), List.mem_filter.mpr ⟨h, decide_eq_true heq'⟩, Finset.pair_comm v u⟩)

-- Scale the leading nonzero coefficient to one.
private def checkForm (s : List F) (a b c : F) : Bool :=
  decide (b ^ 2 - a * c = 0) || decide ((countedPairs s a b c).card ≤ 2)

/-- Check a candidate against the normalized coefficient triples enumerated using `0`,
`1`, and the remaining field elements. -/
def checkGood (remaining s : List F) : Bool :=
  let fieldElements := 0 :: 1 :: remaining
  (fieldElements.all fun c => checkForm s 0 1 c) &&
    (fieldElements.all fun b => fieldElements.all fun c => checkForm s 1 b c)

private theorem checkForm_sound (s : List F) {a b c : F}
    (h : checkForm s a b c = true) (hd : b ^ 2 - a * c ≠ 0) :
    unorderedPairCount s.toFinset a b c ≤ 2 := by
  rcases Bool.or_eq_true_iff.mp h with hs | hs
  · exact (hd (of_decide_eq_true hs)).elim
  · exact (Finset.card_le_card (solutionPairs_subset_countedPairs s a b c)).trans
      (of_decide_eq_true hs)

private theorem count_scaled (s : Finset F) (a b c k : F) (hk : k ≠ 0) :
    unorderedPairCount s a b c = unorderedPairCount s (k * a) (k * b) (k * c) := by
  unfold unorderedPairCount
  congr 1
  ext t
  have hscale (u v : F) :
      equation (k * a) (k * b) (k * c) u v = k * equation a b c u v := by
    unfold equation
    ring
  simp only [mem_solutionPairs, hscale, mul_eq_zero, hk, false_or]

/-- When the residue list covers the field besides zero and one, the witness check
implies the projective 2-Sidon property. -/
theorem checkGood_sound [Fintype F] (remaining : List F)
    (remaining_univ : (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val)
    (s : List F) (h : checkGood remaining s = true) :
    IsProjectiveTwoSidon s.toFinset := by
  have mem_fieldElements (x : F) : x ∈ 0 :: 1 :: remaining := by
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : x = 1
    · simp [h1]
    have hx : x ∈ (remaining : Multiset F) := by
      rw [remaining_univ, Finset.mem_val, Finset.mem_erase, Finset.mem_erase]
      exact ⟨h1, h0, Finset.mem_univ x⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Multiset.mem_coe.mp hx))
  obtain ⟨hzero, hone⟩ := Bool.and_eq_true_iff.mp h
  intro a b c hd
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro hb
      exact hd (by simp [hb])
    rw [count_scaled _ _ _ _ b⁻¹ (inv_ne_zero hb), mul_zero, inv_mul_cancel₀ hb]
    exact checkForm_sound _ (List.all_eq_true.mp hzero _ (mem_fieldElements _)) (by simp)
  · rw [count_scaled _ _ _ _ a⁻¹ (inv_ne_zero ha), inv_mul_cancel₀ ha]
    refine checkForm_sound _
      (List.all_eq_true.mp (List.all_eq_true.mp hone _ (mem_fieldElements _)) _
        (mem_fieldElements _)) ?_
    have hdisc : (a⁻¹ * b) ^ 2 - 1 * (a⁻¹ * c) = a⁻¹ ^ 2 * (b ^ 2 - a * c) := by
      calc
        _ = (a⁻¹ * b) ^ 2 - (a⁻¹ * a) * (a⁻¹ * c) := by rw [inv_mul_cancel₀ ha]
        _ = _ := by ring
    rw [hdisc]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha)) hd

end D5.S3.Arith.FiniteFields.ProjectiveSidon
