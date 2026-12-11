/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon13
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon13
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/FiniteFields/ProjectiveSidon13.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon13.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon13.result
   digest: The largest projective 2-Sidon set over the field with thirteen elements has size five. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Projective 2-Sidon sets over the field with thirteen elements

The case `q = 13`, `h = 2` of
[Nagy and Weiner, Problem 6.4](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4).
Admissible pairs form a matching, so every set of size at most five qualifies.
A finite check excludes each six-element set containing zero and one, which
suffices by affine normalization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon13

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private abbrev F := ZMod 13

private def equation (a b c u v : F) : F :=
  a * u * v + b * (u + v) + c

private noncomputable def solutionPairs (s : Finset F) (a b c : F) : Finset (Finset F) := by
  classical
  exact (s.powersetCard 2).filter fun t =>
    ∃ u v : F, u ≠ v ∧ t = {u, v} ∧ equation a b c u v = 0

private noncomputable def unorderedPairCount (s : Finset F) (a b c : F) : ℕ :=
  (solutionPairs s a b c).card

/-- For each admissible projective coefficient triple, at most two two-element subsets
solve the equation. Nonzero scaling preserves both admissibility and the solutions. -/
def IsProjectiveTwoSidon (s : Finset (ZMod 13)) : Prop :=
  ∀ a b c : ZMod 13, b ^ 2 - a * c ≠ 0 → unorderedPairCount s a b c ≤ 2

private theorem mem_solutionPairs {s t : Finset F} {a b c : F} :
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

private theorem partner_unique {a b c u v w : F} (hd : b ^ 2 - a * c ≠ 0)
    (hv : equation a b c u v = 0) (hw : equation a b c u w = 0) : v = w := by
  have hlinear (x : F) : equation a b c u x = (a * u + b) * x + (b * u + c) := by
    unfold equation
    ring
  rw [hlinear] at hv hw
  have hcoef : a * u + b ≠ 0 := by
    intro h
    have hc : b * u + c = 0 := by simpa [h] using hv
    apply hd
    calc
      b ^ 2 - a * c = b * (a * u + b) - a * (b * u + c) := by ring
      _ = 0 := by simp [h, hc]
  exact mul_left_cancel₀ hcoef (add_right_cancel (hv.trans hw.symm))

private theorem solution_at_endpoint {s t : Finset F} {a b c x : F}
    (ht : t ∈ solutionPairs s a b c) (hx : x ∈ t) :
    ∃ y : F, t = {x, y} ∧ equation a b c x y = 0 := by
  obtain ⟨u, v, _, _, _, rfl, hz⟩ := mem_solutionPairs.mp ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | hx
  · exact ⟨v, rfl, hz⟩
  · subst x
    have hsymm : equation a b c v u = equation a b c u v := by
      unfold equation
      ring
    exact ⟨u, Finset.pair_comm u v, hsymm.trans hz⟩

private theorem sidon_of_card_le_five (s : Finset F) (hs : s.card ≤ 5) :
    IsProjectiveTwoSidon s := by
  intro a b c hd
  let pairs := solutionPairs s a b c
  have hdis : (pairs : Set (Finset F)).PairwiseDisjoint id := by
    intro t ht r hr hne
    apply Finset.disjoint_left.mpr
    intro x hxt hxr
    obtain ⟨y, hty, hy⟩ := solution_at_endpoint ht hxt
    obtain ⟨z, hrz, hz⟩ := solution_at_endpoint hr hxr
    apply hne
    rw [hty, hrz, partner_unique hd hy hz]
  have hsub : pairs.biUnion id ⊆ s := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, v, hu, hv, _, rfl, _⟩ := mem_solutionPairs.mp ht
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl
    · exact hu
    · exact hv
  have hpaircard : ∀ t ∈ pairs, (id t : Finset F).card = 2 := by
    intro t ht
    obtain ⟨u, v, _, _, hne, rfl, _⟩ := mem_solutionPairs.mp ht
    exact Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis, Finset.sum_const_nat hpaircard] at hle
  change pairs.card ≤ 2
  omega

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
    refine Finset.mem_map.mpr ⟨{x, y}, mem_solutionPairs.mpr ⟨x, y, hx, hy, ?_, rfl, ?_⟩, ?_⟩
    · exact fun h => hne (congrArg f h)
    · exact (hform x y).symm.trans hz
    · change ({x, y} : Finset F).map f = {f x, f y}
      simp only [Finset.map_insert, Finset.map_singleton]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  exact hle.trans (hs a' b' c' hdisc')

private abbrev Edge := F × F
private abbrev Matching := Edge × Edge × Edge

-- Pair the first element with each of the other five in turn.
private def matchings : List F → List Matching
  | [u, v, w, x, y, z] =>
    [((u, v), (w, x), (y, z)), ((u, v), (w, y), (x, z)), ((u, v), (w, z), (x, y)),
     ((u, w), (v, x), (y, z)), ((u, w), (v, y), (x, z)), ((u, w), (v, z), (x, y)),
     ((u, x), (v, w), (y, z)), ((u, x), (v, y), (w, z)), ((u, x), (v, z), (w, y)),
     ((u, y), (v, w), (x, z)), ((u, y), (v, x), (w, z)), ((u, y), (v, z), (w, x)),
     ((u, z), (v, w), (x, y)), ((u, z), (v, x), (w, y)), ((u, z), (v, y), (w, x))]
  | _ => []

-- The cross product of the two rows (uv, u+v, 1) proposes the coefficients.
private def coefficients (p q : Edge) : F × F × F :=
  let pp := p.1 * p.2
  let ps := p.1 + p.2
  let qp := q.1 * q.2
  let qs := q.1 + q.2
  (ps - qs, qp - pp, pp * qs - qp * ps)

private def pairFinsets (edges : List Edge) : Finset (Finset F) :=
  (edges.map fun p => ({p.1, p.2} : Finset F)).toFinset

private def checkPairs (s : List F) (a b c : F) (edges : List Edge) : Bool :=
  decide (b ^ 2 - a * c ≠ 0) &&
    (edges.all (fun p => decide (equation a b c p.1 p.2 = 0 ∧ p.1 ≠ p.2 ∧
      p.1 ∈ s ∧ p.2 ∈ s)) && decide (2 < (pairFinsets edges).card))

private theorem checkPairs_sound (s : List F) (a b c : F) (edges : List Edge)
    (h : checkPairs s a b c edges = true) :
    b ^ 2 - a * c ≠ 0 ∧ 2 < unorderedPairCount s.toFinset a b c := by
  unfold checkPairs at h
  obtain ⟨hdisc, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hedges, hcard⟩ := Bool.and_eq_true_iff.mp hrest
  have hsub : pairFinsets edges ⊆ solutionPairs s.toFinset a b c := by
    intro t ht
    rw [pairFinsets, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨hz, hne, hu, hv⟩ := of_decide_eq_true (List.all_eq_true.mp hedges p hp)
    exact mem_solutionPairs.mpr
      ⟨p.1, p.2, List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv, hne, rfl, hz⟩
  exact ⟨of_decide_eq_true hdisc, lt_of_lt_of_le (of_decide_eq_true hcard)
    (Finset.card_le_card hsub)⟩

private def checkMatching (s : List F) (m : Matching) : Bool :=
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

private def remaining : List F := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

private theorem remaining_univ :
    (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 5000 in
private theorem certificate_valid :
    ((remaining.sublistsLen 4).all fun l => reflect (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem normalized_obstruction (s : Finset F) (hs : s.card = 6)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) : ¬ IsProjectiveTwoSidon s := by
  let t := (s.erase 0).erase 1
  have h1' : (1 : F) ∈ s.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1⟩
  have hc : t.card = 4 := by
    dsimp [t]
    rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0, hs]
  have hsub : t ⊆ ((Finset.univ : Finset F).erase 0).erase 1 :=
    Finset.erase_subset_erase 1 (Finset.erase_subset_erase 0 (Finset.subset_univ s))
  have h : t.val ∈ (remaining : Multiset F).powersetCard 4 := by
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
  have checked := List.all_eq_true.mp certificate_valid l hl
  obtain ⟨a, b, c, hd, hbad⟩ := reflect_sound (0 :: 1 :: l) checked
  rw [he] at hbad
  exact fun hgood => (not_lt_of_ge (hgood a b c hd)) hbad

private theorem card_le_five (s : Finset F) (hs : IsProjectiveTwoSidon s) : s.card ≤ 5 := by
  by_contra h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 6 ≤ s.card by omega)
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
  have hcard : (t.map f).card = 6 := (Finset.card_map f).trans htc
  exact normalized_obstruction (t.map f) hcard h0 h1
    (sidon_map_affine (sidon_of_subset hts hs) r d hd)

/-- The maximum size is five. Every set of size at most five qualifies. -/
theorem result :
    ({0, 1, 2, 3, 4} : Finset (ZMod 13)).card = 5 ∧
      ∀ s : Finset (ZMod 13), IsProjectiveTwoSidon s ↔ s.card ≤ 5 := by
  exact ⟨by decide +kernel, fun s => ⟨card_le_five s, sidon_of_card_le_five s⟩⟩

end D5.S3.Arith.FiniteFields.ProjectiveSidon13
