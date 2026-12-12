/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The degree-five Desargues candidate at abelian Cayley order 30. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFiveQuotient
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
/-!
# The degree-five Desargues candidate in Problem 2

Fokam Souop and Bitjoka, arXiv:2611.38617v1, Problem 2 and Proposition 4.11.
A cyclic host of order thirty splits as `ZMod 2 × ZMod 15`. The full involution
fibers of an induced copy would satisfy the order-fifteen quotient obstruction.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open Finset
open FokamSouopBitjokaDesargues (cyclic_equiv desargues)

open scoped BigOperators

private abbrev H := ZMod 2 × R
private abbrev V := FokamSouopBitjokaDesargues.Pair ⊕ FokamSouopBitjokaDesargues.Pair

private def vertical : H := (1, 0)
private def project (label : V ↪ H) (v : V) : R := (label v).2

private theorem same_fiber_difference {s t : H} (h : t.2 = s.2) (hne : s ≠ t) :
    t - s = vertical := by
  apply Prod.ext
  · have h₁ : s.1 ≠ t.1 := fun e => hne (Prod.ext e h.symm)
    exact (show ∀ u v : ZMod 2, u ≠ v → v - u = 1 by decide) _ _ h₁
  · exact sub_eq_zero.mpr h

private theorem project_cap (label : V ↪ H) (x : R) :
    (fiber (project label) x).card ≤ 2 := by
  let f : V → ZMod 2 := fun v => (label v).1
  have h : Set.InjOn f ↑(fiber (project label) x) := by
    intro u hu v hv he
    apply label.injective
    exact Prod.ext he ((mem_fiber.mp hu).trans (mem_fiber.mp hv).symm)
  rw [← card_image_of_injOn h]
  exact (card_le_card (subset_univ _)).trans (by decide)

private theorem pair_degree : ∀ p, (univ.filter (petersen.Adj p)).card = 3 := by
  decide +kernel

private theorem sheet_common_le_one : ∀ p q, p ≠ q → sheetCommon p q ≤ 1 := by
  decide +kernel

private theorem opposite_neighbors (p q : Pair) (l r : V) :
    l = Sum.inl p → r = Sum.inr q →
    (∀ w : V, w ∈ incident (p, q) ↔
      petersen.bipartiteDoubleCover.Adj l w ∨ petersen.bipartiteDoubleCover.Adj r w) := by
  rintro rfl rfl (w | w) <;>
    simp [incident, SimpleGraph.bipartiteDoubleCover]

private theorem full_fiber_ends {S : Finset H} (hvert : vertical ∈ S)
    (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    (x : (↑(fullFibers (project label)) : Type)) :
    ∃ e : Edge, petersen.Adj e.1 e.2 ∧
      fiber (project label) x.val = {Sum.inl e.1, Sum.inr e.2} := by
  have hx : (fiber (project label) x.val).card = 2 := (mem_filter.mp x.property).2
  obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hx
  have hu : project label u = x.val := mem_fiber.mp (by rw [heq]; simp)
  have hv : project label v = x.val := mem_fiber.mp (by rw [heq]; simp)
  have h := (hAdj u v).mpr
    (same_fiber_difference (hv.trans hu.symm) (label.injective.ne huv) ▸ hvert)
  cases u with
  | inl p =>
    cases v with
    | inl q => exact False.elim h
    | inr q => exact ⟨(p, q), h, heq⟩
  | inr q =>
    cases v with
    | inl p => exact ⟨(p, q), h.symm, by simpa [pair_comm] using heq⟩
    | inr p => exact False.elim h

private theorem full_fibers_compatible {S : Finset H} (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    {x y : R} {e f : Edge} (hne : x ≠ y)
    (hxe : petersen.Adj e.1 e.2) (hyf : petersen.Adj f.1 f.2)
    (hx : fiber (project label) x = {Sum.inl e.1, Sum.inr e.2})
    (hy : fiber (project label) y = {Sum.inl f.1, Sum.inr f.2}) :
    compatible e f := by
  have hlx : project label (.inl e.1) = x := mem_fiber.mp (by rw [hx]; simp)
  have hrx : project label (.inr e.2) = x := mem_fiber.mp (by rw [hx]; simp)
  have hly : project label (.inl f.1) = y := mem_fiber.mp (by rw [hy]; simp)
  have hry : project label (.inr f.2) = y := mem_fiber.mp (by rw [hy]; simp)
  have hl : e.1 ≠ f.1 := fun h => hne (hlx.symm.trans (by rw [h, hly]))
  have hr : e.2 ≠ f.2 := fun h => hne (hrx.symm.trans (by rw [h, hry]))
  have ht {u v : V} (he : project label u = project label v) (hn : u ≠ v) :
      label v = label u + vertical := by
    have h := same_fiber_difference he.symm (label.injective.ne hn)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hL := ht (hlx.trans hrx.symm) (by simp : (Sum.inl e.1 : V) ≠ Sum.inr e.2)
  have hR := ht (hry.trans hly.symm) (by simp : (Sum.inr f.2 : V) ≠ Sum.inl f.1)
  have heq : label (.inl f.1) - label (.inr e.2) =
      label (.inr f.2) - label (.inl e.1) := by
    rw [hL, hR, add_sub_add_right_eq_sub]
  have hc : petersen.Adj e.1 f.2 ↔ petersen.Adj f.1 e.2 := by
    rw [petersen.adj_comm f.1 e.2]
    change petersen.bipartiteDoubleCover.Adj (.inl e.1) (.inr f.2) ↔
      petersen.bipartiteDoubleCover.Adj (.inr e.2) (.inl f.1)
    rw [hAdj, hAdj, heq]
  have hn : ¬ petersen.Adj e.1 f.2 := by
    intro ha
    have hb := hc.mp ha
    have hc' := sheet_common_le_one _ _ hl
    unfold sheetCommon at hc'
    exact hr (card_le_one.mp hc' _ (mem_filter.mpr ⟨mem_univ _, hxe, hb⟩)
      _ (mem_filter.mpr ⟨mem_univ _, ha, hyf⟩))
  exact ⟨hn, mt hc.mpr hn⟩

private def projectedSteps (S : Finset H) : Finset R := (S.erase vertical).image Prod.snd

private theorem zero_not_projected {S : Finset H} (hzero : 0 ∉ S) :
    0 ∉ projectedSteps S := by
  intro h
  obtain ⟨s, hs, hz⟩ := mem_image.mp h
  obtain ⟨hn, hmem⟩ := mem_erase.mp hs
  by_cases h : s = 0
  · exact hzero (h ▸ hmem)
  · have e := same_fiber_difference (s := (0 : H)) (t := s) hz (Ne.symm h)
    exact hn (by simpa only [sub_zero] using e)

private theorem mem_projected {S : Finset H} {s : H} (hs : s ∈ S) (hn : s.2 ≠ 0) :
    s.2 ∈ projectedSteps S := by
  exact mem_image_of_mem Prod.snd (mem_erase.mpr ⟨fun h => hn (congrArg Prod.snd h), hs⟩)

private theorem external_neighbors {S : Finset H} (hvert : vertical ∈ S)
    (hS : S.card = 5) (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    {x : R} {e : Edge} (hxe : petersen.Adj e.1 e.2)
    (hx : fiber (project label) x = {Sum.inl e.1, Sum.inr e.2}) :
    (projectedSteps S).card = 4 ∧
    neighbors (projectedSteps S) x ⊆ singleFibers (project label) ∧
    ∀ v, project label v ∈ neighbors (projectedSteps S) x ↔
      v ∈ incident e ∧ project label v ≠ x := by
  let T := projectedSteps S
  let F := (incident e).filter (fun v => project label v ≠ x)
  have hs {v : V} (hv : v ∈ F) : project label v ∈ singleFibers (project label) := by
    obtain ⟨hi, hn⟩ := mem_filter.mp hv
    suffices h : (fiber (project label) (project label v)).card = 1 by
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    have hpos : 0 < (fiber (project label) (project label v)).card :=
      card_pos.mpr ⟨v, mem_fiber.mpr rfl⟩
    have hcap := project_cap label (project label v)
    by_contra hne
    have htwo : (fiber (project label) (project label v)).card = 2 := by omega
    obtain ⟨f, hf, hfy⟩ := full_fiber_ends hvert label hAdj
      ⟨project label v, mem_filter.mpr ⟨mem_univ _, htwo⟩⟩
    have hc := full_fibers_compatible label hAdj hn.symm hxe hf hx hfy
    have hm : v = Sum.inl f.1 ∨ v = Sum.inr f.2 := by
      have hm : v ∈ fiber (project label) (project label v) := mem_fiber.mpr rfl
      rw [hfy] at hm
      simpa using hm
    rcases hm with h | h
    · exact hc.2 (SimpleGraph.Adj.symm (by simpa [h, incident] using hi : petersen.Adj e.2 f.1))
    · exact hc.1 (by simpa [h, incident] using hi)
  have hsub : F.image (project label) ⊆ neighbors T x := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨hi, hn⟩ := mem_filter.mp hv
    have hl : project label (.inl e.1) = x := mem_fiber.mp (by rw [hx]; simp)
    have hr : project label (.inr e.2) = x := mem_fiber.mp (by rw [hx]; simp)
    have step (u : V) (hu : project label u = x) (hadj : petersen.bipartiteDoubleCover.Adj u v) :
        project label v ∈ neighbors T x := by
      apply mem_neighbors.mpr
      rw [← hu]
      refine mem_projected ((hAdj u v).mp hadj) (sub_ne_zero.mpr ?_)
      change project label v ≠ project label u
      rw [hu]
      exact hn
    exact ((opposite_neighbors _ _ _ _ rfl rfl v).mp hi).elim (step _ hl) (step _ hr)
  have hcardI : (incident e).card = 6 := by rw [incident, card_disjSum, pair_degree, pair_degree]
  have hfiberI : (incident e).filter (fun v => project label v = x) = fiber (project label) x := by
    ext v
    rw [mem_filter, mem_fiber]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hv : v ∈ fiber (project label) x := mem_fiber.mpr h
    rw [hx] at hv
    rcases (show v = Sum.inl e.1 ∨ v = Sum.inr e.2 by simpa using hv) with he | he
    · simpa [he, incident] using hxe.symm
    · simpa [he, incident] using hxe
  have hfcard : F.card = 4 := by
    have h := card_filter_add_card_filter_not (s := incident e) (fun v => project label v = x)
    rw [hfiberI, hx, card_insert_of_notMem (by simp), card_singleton, hcardI] at h
    exact Nat.add_left_cancel (show 2 + F.card = 2 + 4 from h)
  have hinj : Set.InjOn (project label) ↑F := by
    intro u hu v _ he
    obtain ⟨w, _, hw⟩ := fiber_single (hs hu)
    exact (hw u rfl).trans (hw v he.symm).symm
  have hcard : (F.image (project label)).card = 4 := (card_image_of_injOn hinj).trans hfcard
  have hTle : T.card ≤ 4 :=
    card_image_le.trans (by rw [card_erase_of_mem hvert, hS])
  have hT : T.card = 4 := by
    have hc := card_le_card hsub
    rw [hcard, neighbors, card_map] at hc
    exact le_antisymm hTle hc
  have heq : F.image (project label) = neighbors T x :=
    eq_of_subset_of_card_le hsub (by rw [neighbors, card_map, hT, hcard])
  refine ⟨hT, ?_, ?_⟩
  · intro y hy
    rw [← heq] at hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hs hv
  · intro v
    refine ⟨fun hv => ?_, fun hv => hsub (mem_image_of_mem _ (mem_filter.mpr hv))⟩
    rw [← heq] at hv
    obtain ⟨w, hw, hwv⟩ := mem_image.mp hv
    obtain ⟨z, _, hz⟩ := fiber_single (hs hw)
    have h : v = w := (hz v hwv.symm).trans (hz w rfl).symm
    exact mem_filter.mp (h.symm ▸ hw)

private theorem vertical_mem {S : Finset H} (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) : vertical ∈ S := by
  by_contra hm
  let neg : (↑S : Type) → (↑S : Type) := fun x => ⟨-x.val, hneg x.val x.property⟩
  have hinv : Function.Involutive neg := fun x => Subtype.ext (neg_neg x.val)
  let σ : Equiv.Perm (↑S : Type) := ⟨neg, neg, hinv, hinv⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : σ ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    apply Equiv.ext
    intro x
    exact hinv x
  have hfix : ∀ t : H, t = -t → t = 0 ∨ t = vertical := by decide +kernel
  have hsupp : σ.support = univ := by
    apply eq_univ_of_forall
    intro x
    apply Equiv.Perm.mem_support.mpr
    intro he
    have hx : x.val = -x.val := (congrArg Subtype.val he).symm
    rcases hfix _ hx with hz | hv
    · exact hzero (hz ▸ x.property)
    · exact hm (hv ▸ x.property)
  have hcard : Fintype.card (↑S : Type) = 5 := by simpa using hS
  have h := Equiv.Perm.card_compl_support_modEq hpow
  rw [hsupp, compl_univ, card_empty, hcard] at h
  exact (show ¬(0 ≡ 5 [MOD 2]) by decide) h

private theorem projected_neg {S : Finset H} (hneg : ∀ s ∈ S, -s ∈ S)
    {z : R} (hz : z ∈ projectedSteps S) : -z ∈ projectedSteps S := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  obtain ⟨hn, hS⟩ := mem_erase.mp hs
  refine mem_image.mpr ⟨-s, mem_erase.mpr ⟨?_, hneg _ hS⟩, rfl⟩
  intro he
  have h := congrArg Neg.neg he
  rw [neg_neg, show -vertical = vertical by decide] at h
  exact hn h

private theorem paired_steps {T : Finset R} (hT : T.card = 4) (hzero : 0 ∉ T)
    (hneg : ∀ t ∈ T, -t ∈ T) : ∃ a b, T = steps a b := by
  have hfixed : ∀ t : R, t = -t → t = 0 := by decide +kernel
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have hna := hneg a ha
  have hna' : -a ≠ a := fun h => hzero ((hfixed a h.symm) ▸ ha)
  let U := (T.erase a).erase (-a)
  have hU : U.card = 2 := by
    rw [show U = (T.erase a).erase (-a) from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hna', hna⟩), card_erase_of_mem ha, hT]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < U.card by omega)
  have hbT := (mem_erase.mp (mem_erase.mp hb).2).2
  have hnb : -b ∈ U := by
    obtain ⟨hbna, h⟩ := mem_erase.mp hb
    obtain ⟨hba, _⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hneg b hbT⟩⟩
    · exact fun h => hba (neg_injective h)
    · intro h
      have hh := congrArg Neg.neg h
      rw [neg_neg] at hh
      exact hbna hh
  have hbne : b ≠ -b := fun h => hzero ((hfixed b h) ▸ hbT)
  have hUeq : U = {b, -b} := by
    apply (eq_of_subset_of_card_le (s := ({b, -b} : Finset R)) (t := U) ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hb
      · exact hnb
    · rw [hU, card_insert_of_notMem (by simpa using hbne), card_singleton]
  refine ⟨a, b, ?_⟩
  rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hna', hna⟩)]
  change insert a (insert (-a) U) = _
  rw [hUeq]
  rfl

private def shareNeighbor (p q : Pair) : Prop :=
  ∃ w, petersen.Adj p w ∧ petersen.Adj q w

private instance (p q : Pair) : Decidable (shareNeighbor p q) :=
  inferInstanceAs (Decidable (∃ w, petersen.Adj p w ∧ petersen.Adj q w))

private theorem sheet_two_hops : ∀ p q : Pair,
    ∃ m, shareNeighbor p m ∧ shareNeighbor m q := by decide +kernel

private theorem quotient_generates {S : Finset H} (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S) :
    AddSubgroup.closure (↑(projectedSteps S) : Set R) = ⊤ := by
  let K := AddSubgroup.closure (↑(projectedSteps S) : Set R)
  have hadj (u v : V) (h : petersen.bipartiteDoubleCover.Adj u v) :
      project label v - project label u ∈ K := by
    by_cases hz : project label v - project label u = 0
    · rw [hz]
      exact K.zero_mem
    · exact AddSubgroup.subset_closure (mem_projected ((hAdj u v).mp h) hz)
  have hcomp (u v w : V) (h₁ : project label v - project label u ∈ K)
      (h₂ : project label w - project label v ∈ K) : project label w - project label u ∈ K := by
    have h := K.add_mem h₂ h₁
    rwa [sub_add_sub_cancel] at h
  have hhop (p q : Pair) (h : shareNeighbor p q) :
      project label (.inl q) - project label (.inl p) ∈ K := by
    obtain ⟨w, hp, hq⟩ := h
    exact hcomp (.inl p) (.inr w) (.inl q) (hadj _ _ hp) (hadj _ _ hq.symm)
  let p₀ : Pair := ⟨{0, 1}, by decide⟩
  have hleft (q : Pair) : project label (.inl q) - project label (.inl p₀) ∈ K := by
    obtain ⟨m, hp, hq⟩ := sheet_two_hops p₀ q
    exact hcomp _ _ _ (hhop p₀ m hp) (hhop m q hq)
  have hall (v : V) : project label v - project label (.inl p₀) ∈ K := by
    cases v with
    | inl q => exact hleft q
    | inr q =>
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (univ.filter (petersen.Adj q)).card by
        rw [pair_degree]; decide)
      exact hcomp (.inl p₀) (.inl p) (.inr q) (hleft p)
        (hadj _ _ ((mem_filter.mp hp).2.symm))
  let f : V → ZMod 2 × K := fun v =>
    ((label v).1, ⟨project label v - project label (.inl p₀), hall v⟩)
  have hf : Function.Injective f := by
    intro u v h
    apply label.injective
    have h₁ := congrArg (fun z : ZMod 2 × K => z.1) h
    have h₂ := congrArg (fun z : ZMod 2 × K => z.2.val) h
    exact Prod.ext h₁ (sub_left_injective h₂)
  have hcard := Nat.card_le_card_of_injective f hf
  have hV : Nat.card V = 20 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h₂ : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have h₁₅ : Nat.card R = 15 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_prod, hV, h₂] at hcard
  have hd : Nat.card K ∣ 15 := by
    simpa only [h₁₅] using AddSubgroup.card_addSubgroup_dvd_card K
  have hu : Nat.card K ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hl : 10 ≤ Nat.card K := by omega
  have he : Nat.card K = 15 :=
    (show ∀ d : Fin 16, 10 ≤ d.val → d.val ∣ 15 → d.val = 15 by decide)
      ⟨Nat.card K, by omega⟩ hl hd
  exact K.card_eq_iff_eq_top.mp (he.trans h₁₅.symm)

private theorem no_product_copy {S : Finset H} (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S) :
    False := by
  classical
  let A := fullFibers (project label)
  have hvert := vertical_mem hzero hneg hS
  have hnon : A.Nonempty := by
    by_contra hn
    have hc (x : R) : (fiber (project label) x).card ≤ 1 := by
      have hcap := project_cap label x
      by_contra! h
      have htwo : (fiber (project label) x).card = 2 := by omega
      exact hn ⟨x, mem_filter.mpr ⟨mem_univ _, htwo⟩⟩
    have hs := fiber_total (project label)
    have hsum : ∑ x : R, (fiber (project label) x).card ≤ ∑ _x : R, 1 :=
      sum_le_sum (fun x _ => hc x)
    rw [hs, sum_const, smul_eq_mul, show (univ : Finset R).card = 15 by decide] at hsum
    omega
  let e : (↑A : Type) → Edge := fun x => (full_fiber_ends hvert label hAdj x).choose
  have hAdjE (x : (↑A : Type)) : petersen.Adj (e x).1 (e x).2 :=
    (full_fiber_ends hvert label hAdj x).choose_spec.1
  have hFib (x : (↑A : Type)) : fiber (project label) x.val = {Sum.inl (e x).1, Sum.inr (e x).2} :=
    (full_fiber_ends hvert label hAdj x).choose_spec.2
  have hleft (x : (↑A : Type)) : project label (Sum.inl (e x).1) = x.val := by
    apply mem_fiber.mp
    rw [hFib x]
    simp
  have hright (x : (↑A : Type)) : project label (Sum.inr (e x).2) = x.val := by
    apply mem_fiber.mp
    rw [hFib x]
    simp
  have hinj : Function.Injective e := by
    intro x y h
    exact Subtype.ext ((hleft x).symm.trans (by rw [h, hleft y]))
  let E : (↑A : Type) ↪ Edge := ⟨e, hinj⟩
  have hExt (x : (↑A : Type)) :=
    external_neighbors hvert hS label hAdj (hAdjE x) (hFib x)
  obtain ⟨x, hx⟩ := hnon
  have hT := (hExt ⟨x, hx⟩).1
  obtain ⟨a, b, hsteps⟩ := paired_steps hT (zero_not_projected hzero)
    (fun _ => projected_neg hneg)
  have hdeg (y : R) (hy : y ∈ singleFibers (project label)) :
      (neighbors (projectedSteps S) y ∩ A).card ≤ 3 := by
    obtain ⟨v, hv, _⟩ := fiber_single hy
    let N := univ.filter (petersen.bipartiteDoubleCover.Adj v)
    have hfinite : ∀ w : V, (univ.filter (petersen.bipartiteDoubleCover.Adj w)).card = 3 := by
      decide +kernel
    have hn : N.card = 3 := hfinite v
    have hsub : neighbors (projectedSteps S) y ∩ A ⊆ N.image (project label) := by
      intro z hz
      obtain ⟨hzy, hzA⟩ := mem_inter.mp hz
      let z' : (↑A : Type) := ⟨z, hzA⟩
      have hrev : y ∈ neighbors (projectedSteps S) z := by
        rwa [hsteps, ← neighbor_symm, ← hsteps]
      have hi := ((hExt z').2.2 v).mp (hv.symm ▸ hrev)
      rcases (opposite_neighbors _ _ _ _ rfl rfl v).mp hi.1 with h | h
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, h.symm⟩, hleft z'⟩
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, h.symm⟩, hright z'⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq hn)
  refine no_contracted_copy (hsteps ▸ hT) (hsteps ▸ quotient_generates label hAdj)
    (project label) (project_cap label) E ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    exact mem_filter.mpr ⟨mem_univ _, hAdjE x⟩
  · intro x y hne
    exact full_fibers_compatible label hAdj (fun h => hne (Subtype.ext h))
      (hAdjE x) (hAdjE y) (hFib x) (hFib y)
  · intro x hx
    rw [← hsteps]
    exact (hExt ⟨x, hx⟩).2.1
  · intro x v
    rw [← hsteps]
    exact (hExt x).2.2 v
  · intro x v h
    have hm := mem_fiber.mpr h
    rw [hFib x] at hm
    simpa [E] using hm
  · intro y hy
    rw [← hsteps]
    exact hdeg y hy

/-- The structural obstruction applies to an induced embedding in the usual
additive Cayley graph once the host is identified with the cyclic group of order thirty. -/
private theorem no_cayley_copy {G : Type*} [AddCommGroup G] (cyclic : G ≃+ ZMod 30)
    (S : Finset G) (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) :
    IsEmpty (petersen.bipartiteDoubleCover ↪g SimpleGraph.addCayley (S : Set G)) := by
  let crt : ZMod 30 ≃+ H := (ZMod.chineseRemainder (m := 2) (n := 15) (by decide)).toAddEquiv
  let φ := cyclic.trans crt
  let T := S.map φ.toEquiv.toEmbedding
  have hmem (s : G) : φ s ∈ T ↔ s ∈ S := by simp [T]
  have hTzero : 0 ∉ T := by simpa only [map_zero] using mt (hmem 0).mp hzero
  have hTneg (s : H) (hs : s ∈ T) : -s ∈ T := by
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hs
    change -(φ u) ∈ T
    rw [← map_neg]
    exact (hmem (-u)).mpr (hneg u hu)
  refine ⟨fun e => no_product_copy hTzero hTneg (by simpa [T] using hS)
    (e.toEmbedding.trans φ.toEquiv.toEmbedding) ?_⟩
  intro u v
  change petersen.bipartiteDoubleCover.Adj u v ↔ φ (e v) - φ (e u) ∈ T
  rw [← map_sub, hmem, ← e.map_adj_iff, SimpleGraph.addCayley_adj]
  simp only [← sub_eq_add_neg, add_comm (-(e u)), add_comm (-(e v))]
  change (e u ≠ e v ∧ (e v - e u ∈ S ∨ e u - e v ∈ S)) ↔ e v - e u ∈ S
  refine ⟨fun h => h.2.elim id (fun hs => ?_), fun h => ⟨?_, Or.inl h⟩⟩
  · simpa only [neg_sub] using hneg _ hs
  · intro he
    exact hzero (by simpa only [he, sub_self] using h)

/-- No order-30 abelian Cayley graph of degree five contains an induced Desargues graph. -/
theorem result (A : Type*) [AddCommGroup A] [Finite A] (hA : Nat.card A = 30)
    (S : Finset A) (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) :
    IsEmpty (desargues ↪g SimpleGraph.addCayley (S : Set A)) := by
  obtain ⟨φ⟩ := cyclic_equiv hA
  exact no_cayley_copy φ S hzero hneg hS

run_cmd do
  let axioms ← Lean.collectAxioms ``result
  unless axioms.size = 3 ∧ axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected axiom closure for result: {axioms}"

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
