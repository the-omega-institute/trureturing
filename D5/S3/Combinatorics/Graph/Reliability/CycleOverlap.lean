/- GID: D5/S3/Combinatorics/Graph/Reliability/CycleOverlap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/CycleOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shared edges in paired cycles sharpen the all-terminal reliability bounds. -/

import D5.S3.Combinatorics.Graph.Reliability.Hilbert
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-! Coefficient bounds from paired overlaps of simple basis cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Reliability

section ProductsOfSpans

open Finset Submodule Module
open scoped Pointwise

variable {K A E : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Common labels give redundant generators in a product of two spans. -/
private theorem finrank_span_mul_span_le_overlap [LinearOrder E] (x : E → A)
    (s t : Finset E) :
    finrank K (span K (x '' (s : Set E)) * span K (x '' (t : Set E))) ≤
      s.card * t.card - (s ∩ t).card.choose 2 := by
  classical
  let product : Finset (E × E) := s ×ˢ t
  let dropped : Finset (E × E) :=
    ((s ∩ t) ×ˢ (s ∩ t)).filter (fun p => p.1 < p.2)
  let value (p : E × E) := x p.1 * x p.2
  have hd : dropped ⊆ product := by
    intro p hp
    simp only [dropped, mem_filter, mem_product, mem_inter] at hp
    exact mem_product.mpr ⟨hp.1.1.1, hp.1.2.2⟩
  let generators := (product \ dropped).image value
  have hs : (x '' (s : Set E)) * (x '' (t : Set E)) = (generators : Set A) := by
    ext a
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
      change x e * x f ∈ ((generators : Finset A) : Set A)
      apply mem_coe.mpr
      by_cases h : (e, f) ∈ dropped
      · have hh := h
        simp only [dropped, mem_filter, mem_product, mem_inter] at hh
        refine mem_image.mpr ⟨(f, e), mem_sdiff.mpr ⟨?_, ?_⟩, mul_comm _ _⟩
        · exact mem_product.mpr ⟨hh.1.2.1, hh.1.1.2⟩
        · exact fun hr => (not_lt_of_gt hh.2) (mem_filter.mp hr).2
      · exact mem_image.mpr ⟨(e, f), mem_sdiff.mpr ⟨mem_product.mpr ⟨he, hf⟩, h⟩, rfl⟩
    · intro ha
      obtain ⟨⟨e, f⟩, hp, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      obtain ⟨he, hf⟩ := mem_product.mp (mem_sdiff.mp hp).1
      exact ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
  rw [span_mul_span, hs]
  calc
    _ ≤ generators.card := finrank_span_finset_le_card generators
    _ ≤ (product \ dropped).card := card_image_le
    _ = _ := by
      rw [card_sdiff_of_subset hd, card_product_filter_lt]
      exact congrArg (· - _) (card_product s t)

private theorem span_image_erase_eq [DecidableEq E] (x : E → A)
    (s : Finset E) (e : E) (he : e ∈ s) (h : ∑ i ∈ s, x i = 0) :
    span K (x '' (s.erase e : Set E)) = span K (x '' (s : Set E)) := by
  have hr : x e = -(∑ i ∈ s.erase e, x i) := by
    have hsum := sum_erase_add s x he
    rw [h] at hsum
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hsum)
  apply le_antisymm
  · exact span_mono (Set.image_mono (show (↑(s.erase e) : Set E) ⊆ ↑s from erase_subset e s))
  · refine span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    by_cases hEq : i = e
    · subst i
      rw [hr]
      exact neg_mem (sum_mem fun j hj => subset_span ⟨j, hj, rfl⟩)
    · exact subset_span ⟨i, mem_erase.mpr ⟨hEq, hi⟩, rfl⟩

/-- Two relations allow elimination at private labels, preserving the overlap. -/
private theorem finrank_span_mul_span_le_private_edges [LinearOrder E] (x : E → A)
    (s t : Finset E) (e f : E) (he : e ∈ s \ t) (hf : f ∈ t \ s)
    (hs : ∑ i ∈ s, x i = 0) (ht : ∑ i ∈ t, x i = 0) :
    finrank K (span K (x '' (s : Set E)) * span K (x '' (t : Set E))) ≤
      (s.card - 1) * (t.card - 1) - (s ∩ t).card.choose 2 := by
  obtain ⟨hes, het⟩ := mem_sdiff.mp he
  obtain ⟨hft, hfs⟩ := mem_sdiff.mp hf
  have hinter : s.erase e ∩ t.erase f = s ∩ t := by
    ext i
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨⟨_, his⟩, _, hit⟩
      exact ⟨his, hit⟩
    · rintro ⟨his, hit⟩
      exact ⟨⟨fun h => het (h ▸ hit), his⟩, fun h => hfs (h ▸ his), hit⟩
  have hbound := finrank_span_mul_span_le_overlap (K := K) x (s.erase e) (t.erase f)
  rw [span_image_erase_eq (K := K) x s e hes hs,
    span_image_erase_eq (K := K) x t f hft ht, card_erase_of_mem hes,
    card_erase_of_mem hft, hinter] at hbound
  exact hbound

end ProductsOfSpans

section GradedProducts

open Finset Submodule Module
open scoped Pointwise

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem finiteGenerators (U : Submodule K A) [Module.Finite K U] :
    ∃ S : Finset A, span K (S : Set A) = U ∧ S.card ≤ finrank K U := by
  classical
  let b := Module.finBasis K U
  let f (i : Fin (finrank K U)) : A := b i
  refine ⟨univ.image f, ?_, card_image_le.trans (by simp)⟩
  have hr : (↑(univ.image f) : Set A) = Set.range f := by simp [f, Set.image_univ]
  rw [hr, show Set.range f = U.subtype '' Set.range b from Set.range_comp (⇑U.subtype) (⇑b),
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem span_product_finset [DecidableEq A] (S T : Finset A) :
    span K (S : Set A) * span K (T : Set A) =
      span K (↑((S ×ˢ T).image fun p => p.1 * p.2) : Set A) := by
  classical
  rw [span_mul_span]
  congr 1
  ext a
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mem_coe.mpr (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  · intro h
    obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp (mem_coe.mp h)
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact ⟨x, hx, y, hy, rfl⟩

private noncomputable def gradedProduct (U V : ℕ → Submodule K A) (n : ℕ) : Submodule K A :=
  ⨆ ab : (Finset.antidiagonal n : Finset (ℕ × ℕ)),
    U ab.1.1 * V ab.1.2

/-- Finite generator families multiply with convolution of their cardinality bounds. -/
private theorem gradedProduct_generators (U V : ℕ → Submodule K A) (p q : Polynomial ℕ)
    (hU : ∀ n, ∃ S : Finset A, span K (S : Set A) = U n ∧ S.card ≤ p.coeff n)
    (hV : ∀ n, ∃ S : Finset A, span K (S : Set A) = V n ∧ S.card ≤ q.coeff n) (n : ℕ) :
    ∃ S : Finset A, span K (S : Set A) = gradedProduct U V n ∧
      S.card ≤ (p * q).coeff n := by
  classical
  choose u hu huc using hU
  choose v hv hvc using hV
  let gen (ab : ℕ × ℕ) := ((u ab.1) ×ˢ (v ab.2)).image fun p => p.1 * p.2
  refine ⟨(Finset.antidiagonal n).biUnion gen, ?_, ?_⟩
  · have hspan (ab : ℕ × ℕ) : span K (gen ab : Set A) = U ab.1 * V ab.2 := by
      rw [← hu, ← hv]
      exact (span_product_finset (u ab.1) (v ab.2)).symm
    unfold gradedProduct
    apply le_antisymm
    · apply span_le.mpr
      intro a ha
      obtain ⟨ab, hab, hag⟩ := mem_biUnion.mp (mem_coe.mp ha)
      have hmem : a ∈ U ab.1 * V ab.2 := hspan ab ▸ subset_span hag
      exact (le_iSup (fun x : (Finset.antidiagonal n : Finset (ℕ × ℕ)) =>
        U x.1.1 * V x.1.2) ⟨ab, hab⟩) hmem
    · apply iSup_le
      intro ab
      rw [← hspan]
      apply span_mono
      intro a ha
      exact mem_biUnion.mpr ⟨ab.1, ab.2, ha⟩
  · rw [Polynomial.coeff_mul]
    refine card_biUnion_le.trans (sum_le_sum fun ab _ => ?_)
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (huc ab.1) (hvc ab.2)

private noncomputable def constantPiece (n : ℕ) : Submodule K A :=
  if n = 0 then 1 else ⊥

private noncomputable def blockGradedProduct : List (ℕ → Submodule K A) → ℕ → Submodule K A
  | [] => constantPiece
  | U :: L => gradedProduct U (blockGradedProduct L)

/-- The rank bound for a product of graded families is the coefficient of the product
of their rank bounds. The hypotheses give spanning lists for each input family. -/
private theorem blockGradedProduct_generators
    (L : List ((ℕ → Submodule K A) × Polynomial ℕ))
    (h : ∀ B ∈ L, ∀ n, ∃ S : Finset A,
      span K (S : Set A) = B.1 n ∧ S.card ≤ B.2.coeff n) (n : ℕ) :
    ∃ S : Finset A, span K (S : Set A) = blockGradedProduct (L.map Prod.fst) n ∧
      S.card ≤ (L.map Prod.snd).prod.coeff n := by
  induction L generalizing n with
  | nil =>
      classical
      cases n with
      | zero => exact ⟨{1}, by simp [blockGradedProduct, constantPiece, one_eq_span]⟩
      | succ n => exact ⟨∅, by simp [blockGradedProduct, constantPiece]⟩
  | cons U L ih =>
      exact gradedProduct_generators U.1 (blockGradedProduct (L.map Prod.fst))
        U.2 (L.map Prod.snd).prod (h U (List.mem_cons_self ..))
        (fun k => ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) k) n

private theorem finrank_le_of_le_blockGradedProduct
    (L : List ((ℕ → Submodule K A) × Polynomial ℕ))
    (h : ∀ B ∈ L, ∀ n, ∃ S : Finset A,
      span K (S : Set A) = B.1 n ∧ S.card ≤ B.2.coeff n) {U : Submodule K A} {n : ℕ}
    (hU : U ≤ blockGradedProduct (L.map Prod.fst) n) :
    finrank K U ≤ (L.map Prod.snd).prod.coeff n := by
  obtain ⟨S, hS, hc⟩ := blockGradedProduct_generators L h n
  rw [← hS] at hU
  have := Module.Finite.span_of_finite K S.finite_toSet
  exact (Submodule.finrank_mono hU).trans ((finrank_span_finset_le_card S).trans hc)

private theorem graded_family_generators (U : Submodule K A) [Module.Finite K U] {b : ℕ}
    (h : finrank K U ≤ b) :
    ∃ S : Finset A, span K (S : Set A) = U ∧ S.card ≤ b := by
  obtain ⟨S, hs, hS⟩ := finiteGenerators U
  exact ⟨S, hs, hS.trans h⟩

end GradedProducts

section CycleContainment

open Finset Submodule Module

variable {Vertex Edge : Type*} {G : Graph Vertex Edge}

private theorem rotate_closed {n : ℕ} {P : Fin (n + 1) → Prop}
    (step : ∀ i, P i → P (finRotate _ i)) {i : Fin (n + 1)} (hi : P i) :
    ∀ j, P j := by
  have all : ∀ k : ℕ, P ((finRotate (n + 1))^[k] i) := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  intro j
  let k := j - i
  have hk : finCycle k i = j := by
    change i + (j - i) = j
    calc
      i + (j - i) = (j - i) + i := add_comm _ _
      _ = j := sub_add_cancel _ _
  rw [finCycle_eq_finRotate_iterate] at hk
  exact hk ▸ all k.val

/-- Distinct simple cycles form an antichain of edge supports, also for loops and digons. -/
private theorem simpleCycle_eq_of_subset {S T : Finset (Edges G)}
    (hS : IsSimpleCycle G S) (hT : IsSimpleCycle G T) (hST : S ⊆ T) : S = T := by
  obtain ⟨m, v, e, hlinks, rfl⟩ := hS
  obtain ⟨n, w, a, hwlinks, rfl⟩ := hT
  let P (i : Fin (n + 1)) := a i ∈ univ.map e
  have step (i : Fin (n + 1)) (hi : P i) : P (finRotate _ i) := by
    change a i ∈ univ.map e at hi
    change a (finRotate (n + 1) i) ∈ univ.map e
    by_cases hfixed : finRotate (n + 1) i = i
    · rwa [hfixed]
    have hne : (w (finRotate (n + 1) i)).1 ≠ (w i).1 := fun h =>
      hfixed (w.injective (Subtype.val_injective h))
    obtain ⟨j, _, hja⟩ := mem_map.mp hi
    have hjlink : G.IsLink (a i).1 (v j).1 (v (finRotate (m + 1) j)).1 := by
      rw [← hja]
      exact hlinks j
    have hjfixed : finRotate (m + 1) j ≠ j := by
      intro hj
      have hloop := hjlink
      rw [hj] at hloop
      rcases (hwlinks i).eq_and_eq_or_eq_and_eq hloop with h | h
      all_goals exact hne (h.2.trans h.1.symm)
    suffices neighbor :
        ∃ g : Edges G, g ∈ univ.map e ∧ g ≠ a i ∧ G.Inc g.1 (w (finRotate (n + 1) i)).1 by
      obtain ⟨g, hg, hga, hinc⟩ := neighbor
      obtain ⟨k, _, rfl⟩ := mem_map.mp (hST hg)
      rcases hinc.eq_or_eq_of_isLink (hwlinks k) with h | h
      · have hki := w.injective (Subtype.val_injective h)
        simpa only [hki] using hg
      · have hki : i = k := (finRotate (n + 1)).injective
          (w.injective (Subtype.val_injective h))
        exact (hga (congrArg a hki.symm)).elim
    rcases (hwlinks i).right_eq_or_eq hjlink with h | h
    · let j' := (finRotate (m + 1)).symm j
      have hprev : finRotate (m + 1) j' = j := (finRotate (m + 1)).apply_symm_apply _
      have hpne : j' ≠ j := fun hh => hjfixed (hh ▸ hprev)
      refine ⟨e j', mem_map.mpr ⟨j', mem_univ _, rfl⟩, ?_, ?_⟩
      · rw [← hja]
        exact fun hh => hpne (e.injective hh)
      · rw [h, ← hprev]
        exact (hlinks j').inc_right
    · refine ⟨e (finRotate (m + 1) j), mem_map.mpr ⟨_, mem_univ _, rfl⟩, ?_, ?_⟩
      · rw [← hja]
        exact fun hh => hjfixed (e.injective hh)
      · rw [h]
        exact (hlinks _).inc_left
  have hseed : e (0 : Fin (m + 1)) ∈ univ.map e :=
    mem_map.mpr ⟨0, mem_univ _, rfl⟩
  obtain ⟨i, _, hi⟩ := mem_map.mp (hST hseed)
  have hstart : P i := by
    change a i ∈ univ.map e
    rwa [hi]
  apply Subset.antisymm hST
  intro g hg
  obtain ⟨k, _, rfl⟩ := mem_map.mp hg
  exact rotate_closed step hstart k

end CycleContainment

section BlockPolynomials

open Finset Submodule Module
open scoped Pointwise

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

private noncomputable def cycleSpan (G : Graph Vertex Edge) (S : Finset (Edges G)) :
    Submodule (ZMod 2) (CographicAlgebra G) :=
  span (ZMod 2) (edgeVariable G '' (S : Set (Edges G)))

private theorem simpleCycle_nonempty {S : Finset (Edges G)} (hS : IsSimpleCycle G S) :
    S.Nonempty := by
  obtain ⟨n, v, e, _, rfl⟩ := hS
  exact ⟨e 0, mem_map.mpr ⟨0, mem_univ _, rfl⟩⟩

noncomputable def singletonPolynomial (a : ℕ) : Polynomial ℕ :=
  1 + Polynomial.monomial 1 (a - 1)

noncomputable def pairPolynomial (a b t : ℕ) : Polynomial ℕ :=
  1 + Polynomial.monomial 1 (a + b - t - 2) +
    Polynomial.monomial 2 ((a - 1) * (b - 1) - t.choose 2)

noncomputable def cycleBlockPolynomial [DecidableEq (Edges G)]
    (C : I → Finset (Edges G)) : I ⊕ (I × I) → Polynomial ℕ
  | .inl j => singletonPolynomial (C j).card
  | .inr (j, k) => pairPolynomial (C j).card (C k).card ((C j) ∩ (C k)).card

private noncomputable def cycleBlockPiece (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) (n : ℕ) :
    Submodule (ZMod 2) (CographicAlgebra G) :=
  match n, B with
  | 0, _ => 1
  | 1, .inl j => cycleSpan G (C j)
  | 1, .inr (j, k) => cycleSpan G (C j) ⊔ cycleSpan G (C k)
  | 2, .inr (j, k) => cycleSpan G (C j) * cycleSpan G (C k)
  | _, _ => ⊥

private theorem cycleSpan_generators [DecidableEq (Edges G)] (S : Finset (Edges G))
    {e : Edges G} (he : e ∈ S) (h : ∑ j ∈ S, edgeVariable G j = 0) :
    ∃ L : Finset (CographicAlgebra G),
      span (ZMod 2) (L : Set (CographicAlgebra G)) = cycleSpan G S ∧
        L.card ≤ S.card - 1 := by
  classical
  let L := (S.erase e).image (edgeVariable G)
  have hc : (L : Set (CographicAlgebra G)) =
      edgeVariable G '' (S.erase e : Set (Edges G)) := Finset.coe_image
  refine ⟨L, ?_, card_image_le.trans (card_erase_of_mem he).le⟩
  rw [hc]
  exact span_image_erase_eq (K := ZMod 2) (A := CographicAlgebra G) (edgeVariable G) S e he h

set_option maxHeartbeats 1800000 in
-- The generator construction checks all degrees of the singleton and pair factors.
private theorem cycleBlock_generators [LinearOrder (Edges G)] (C : I → Finset (Edges G))
    (hC : ∀ j, IsSimpleCycle G (C j)) (hDistinct : Function.Injective C)
    (B : I ⊕ (I × I)) (hB : ∀ j k, B = .inr (j, k) → j ≠ k) (n : ℕ) :
    ∃ L : Finset (CographicAlgebra G),
      span (ZMod 2) (L : Set (CographicAlgebra G)) = cycleBlockPiece C B n ∧
        L.card ≤ (cycleBlockPolynomial C B).coeff n := by
  cases n with
  | zero =>
      exact ⟨{1}, by cases B <;> simp [cycleBlockPiece, cycleBlockPolynomial,
        singletonPolynomial, pairPolynomial, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one,
        one_eq_span]⟩
  | succ n =>
      cases B with
      | inl j =>
          cases n with
          | zero =>
              obtain ⟨e, he⟩ := simpleCycle_nonempty (hC j)
              simpa [cycleBlockPiece, cycleBlockPolynomial, singletonPolynomial,
                Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one] using
                cycleSpan_generators (C j) he (sum_edgeVariable_eq_zero G (hC j))
          | succ n =>
              exact ⟨∅, by simp [cycleBlockPiece]⟩
      | inr jk =>
          obtain ⟨j, k⟩ := jk
          have hne : C j ≠ C k := fun h => hB j k rfl (hDistinct h)
          let S := C j
          let T := C k
          have hST : ¬ S ⊆ T := fun h => hne (simpleCycle_eq_of_subset (hC j) (hC k) h)
          have hTS : ¬ T ⊆ S := fun h => hne (simpleCycle_eq_of_subset (hC k) (hC j) h).symm
          obtain ⟨e, heS, heT⟩ := not_subset.mp hST
          obtain ⟨f, hfT, hfS⟩ := not_subset.mp hTS
          cases n with
          | zero =>
              let U := S.erase e
              let V := T.erase f
              let : DecidableEq (CographicAlgebra G) := Classical.decEq _
              let L := (U ∪ V).image (edgeVariable G)
              have hU : span (ZMod 2) (edgeVariable G '' (U : Set (Edges G))) = cycleSpan G S :=
                span_image_erase_eq (K := ZMod 2) (A := CographicAlgebra G) (edgeVariable G)
                  S e heS (sum_edgeVariable_eq_zero G (hC j))
              have hV : span (ZMod 2) (edgeVariable G '' (V : Set (Edges G))) = cycleSpan G T :=
                span_image_erase_eq (K := ZMod 2) (A := CographicAlgebra G) (edgeVariable G)
                  T f hfT (sum_edgeVariable_eq_zero G (hC k))
              have hInter : U ∩ V = S ∩ T := by
                ext a
                simp only [U, V, mem_inter, mem_erase]
                constructor
                · rintro ⟨⟨_, haS⟩, _, haT⟩
                  exact ⟨haS, haT⟩
                · rintro ⟨haS, haT⟩
                  exact ⟨⟨fun h => heT (h ▸ haT), haS⟩, fun h => hfS (h ▸ haS), haT⟩
              refine ⟨L, ?_, card_image_le.trans ?_⟩
              · simp only [L, Finset.coe_image, Finset.coe_union, Set.image_union,
                  span_union, hU, hV, cycleBlockPiece, S, T]
              · have hcard := card_inter_add_card_union U V
                rw [hInter, show U.card = S.card - 1 from card_erase_of_mem heS,
                  show V.card = T.card - 1 from card_erase_of_mem hfT] at hcard
                change (U ∪ V).card ≤ (pairPolynomial S.card T.card (S ∩ T).card).coeff 1
                simp [pairPolynomial, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one]
                have hposS : 0 < S.card := card_pos.mpr ⟨e, heS⟩
                have hposT : 0 < T.card := card_pos.mpr ⟨f, hfT⟩
                omega
          | succ n =>
              cases n with
              | zero =>
                  have hfin : Module.Finite (ZMod 2) (cycleSpan G S * cycleSpan G T) := by
                    unfold cycleSpan
                    rw [span_mul_span]
                    exact Module.Finite.span_of_finite _ ((S.finite_toSet.image _).mul (T.finite_toSet.image _))
                  have h := finrank_span_mul_span_le_private_edges (K := ZMod 2)
                    (A := CographicAlgebra G) (edgeVariable G) S T e f
                    (mem_sdiff.mpr ⟨heS, heT⟩) (mem_sdiff.mpr ⟨hfT, hfS⟩)
                    (sum_edgeVariable_eq_zero G (hC j)) (sum_edgeVariable_eq_zero G (hC k))
                  change finrank (ZMod 2) (cycleSpan G S * cycleSpan G T) ≤ _ at h
                  simpa [cycleBlockPiece, cycleBlockPolynomial, pairPolynomial,
                    Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one, S, T] using
                    graded_family_generators _ h
              | succ n =>
                  exact ⟨∅, by simp [cycleBlockPiece]⟩

end BlockPolynomials

section BlockPartition

open Finset Submodule Module
open scoped Pointwise

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge} [DecidableEq I]

def blockIndices : I ⊕ (I × I) → Finset I
  | .inl j => {j}
  | .inr (j, k) => {j, k}

def allBlockIndices : List (I ⊕ (I × I)) → Finset I
  | [] => ∅
  | B :: L => blockIndices B ∪ allBlockIndices L

private theorem cycleProduct_le_blockPiece (C : I → Finset (Edges G))
    (B : I ⊕ (I × I)) (J : Finset I) (h : J ⊆ blockIndices B)
    (hB : ∀ j k, B = .inr (j, k) → j ≠ k) :
    (∏ j ∈ J, cycleSpan G (C j)) ≤ cycleBlockPiece C B J.card := by
  cases B with
  | inl j =>
      have hh : J ⊆ {j} := h
      rcases Finset.subset_singleton_iff.mp hh with rfl | rfl <;> simp [cycleBlockPiece]
  | inr jk =>
      obtain ⟨j, k⟩ := jk
      have hjk := hB j k rfl
      have hJ : J ⊆ {j, k} := h
      by_cases hj : j ∈ J
      · by_cases hk : k ∈ J
        · have hEq : J = {j, k} := by
            apply Subset.antisymm hJ
            intro l hl
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with rfl | rfl <;> assumption
          subst J
          simp [cycleBlockPiece, hjk]
        · have hEq : J = {j} := by
            ext l
            specialize @hJ l
            grind
          subst J
          simp [cycleBlockPiece]
      · have hJ' : J ⊆ {k} := by
          intro l hl
          specialize hJ hl
          grind
        rcases Finset.subset_singleton_iff.mp hJ' with rfl | rfl
        · simp [cycleBlockPiece]
        · simp [cycleBlockPiece]

private theorem cycleProduct_le_blockGradedProduct (C : I → Finset (Edges G))
    (L : List (I ⊕ (I × I))) (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k)
    (J : Finset I) (hJ : J ⊆ allBlockIndices L) :
    (∏ j ∈ J, cycleSpan G (C j)) ≤ blockGradedProduct (L.map (cycleBlockPiece C)) J.card := by
  induction L generalizing J with
  | nil =>
      have : J = ∅ := Finset.subset_empty.mp hJ
      subst J
      simp [blockGradedProduct, constantPiece]
  | cons B L ih =>
      let J₁ := J ∩ blockIndices B
      let J₂ := J \ blockIndices B
      have h₁ : J₁ ⊆ blockIndices B := inter_subset_right
      have h₂ : J₂ ⊆ allBlockIndices L := by
        intro j hj
        obtain ⟨hj, hnot⟩ := mem_sdiff.mp hj
        have hor : j ∈ blockIndices B ∨ j ∈ allBlockIndices L := mem_union.mp (hJ hj)
        exact hor.resolve_left hnot
      have hdisj : Disjoint J₁ J₂ := by
        refine disjoint_left.mpr ?_
        intro i hi₁ hi₂
        exact (mem_sdiff.mp hi₂).2 (h₁ hi₁)
      have hUnion : J₁ ∪ J₂ = J := by
        ext i
        simp only [J₁, J₂, mem_union, mem_inter, mem_sdiff]
        tauto
      have hcard : J₁.card + J₂.card = J.card := by
        rw [← card_union_of_disjoint hdisj, hUnion]
      have hpair : ∀ j k, B = .inr (j, k) → j ≠ k := by
        rintro j k rfl
        exact hL j k (List.mem_cons_self ..)
      have hsub := ih (fun j k hj => hL j k (List.mem_cons_of_mem _ hj)) J₂ h₂
      have hfirst := cycleProduct_le_blockPiece C B J₁ h₁ hpair
      change _ ≤ gradedProduct (cycleBlockPiece C B)
        (blockGradedProduct (L.map (cycleBlockPiece C))) J.card
      calc
        _ = (∏ j ∈ J₁, cycleSpan G (C j)) * (∏ j ∈ J₂, cycleSpan G (C j)) := by
          rw [← Finset.prod_union hdisj, hUnion]
        _ ≤ cycleBlockPiece C B J₁.card *
            blockGradedProduct (L.map (cycleBlockPiece C)) J₂.card :=
          mul_le_mul' hfirst hsub
        _ ≤ _ := by
          unfold gradedProduct
          have hmem : (J₁.card, J₂.card) ∈ Finset.antidiagonal J.card :=
            Finset.mem_antidiagonal.mpr hcard
          exact le_iSup (fun ab : (Finset.antidiagonal J.card : Finset (ℕ × ℕ)) =>
            cycleBlockPiece C B ab.1.1 *
              blockGradedProduct (L.map (cycleBlockPiece C)) ab.1.2) ⟨_, hmem⟩

end BlockPartition

section CycleProducts

open Finset Submodule Module
open scoped Pointwise

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

private noncomputable def cycleSubsetSum [DecidableEq I] [Fintype I] (C : I → Finset (Edges G)) (n : ℕ) :
    Submodule (ZMod 2) (CographicAlgebra G) :=
  ⨆ J : (univ.powersetCard n : Finset (Finset I)), ∏ j ∈ J.1, cycleSpan G (C j)

private theorem prod_mem_product_submodules {K A β : Type*} [Field K] [CommRing A] [Algebra K A]
    (s : Finset β) (f : β → A) (U : β → Submodule K A)
    (hf : ∀ j ∈ s, f j ∈ U j) :
    (∏ j ∈ s, f j) ∈ ∏ j ∈ s, U j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [prod_empty]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert j s hj ih =>
      rw [prod_insert hj, prod_insert hj]
      exact Submodule.mul_mem_mul (hf j (mem_insert_self ..))
        (ih fun k hk => hf k (mem_insert_of_mem hk))

/-- The matching part of Equation (15) transports squarefree generators into distinct cycle slots. -/
private theorem deletableSquarefreePiece_le_cycleSubsetSum [DecidableEq I] [Fintype I]
    (C : I → Finset (Edges G))
    (hMatch : ∀ S : Finset (Edges G), ¬ DisconnectedAfter G S →
      ∃ f : S ↪ I, ∀ e : S, e.1 ∈ C (f e)) (n : ℕ) :
    deletableSquarefreePiece G n ≤ cycleSubsetSum C n := by
  apply span_le.mpr
  rintro _ ⟨S, hcard, hcon, rfl⟩
  obtain ⟨f, hf⟩ := hMatch S hcon
  let J := S.attach.map f
  have hJ : J ∈ (univ : Finset I).powersetCard n :=
    mem_powersetCard.mpr ⟨subset_univ _, by simpa [J] using hcard⟩
  have hle : (∏ j ∈ J, cycleSpan G (C j)) ≤ cycleSubsetSum C n :=
    le_iSup (fun T : (univ.powersetCard n : Finset (Finset I)) =>
      ∏ j ∈ T.1, cycleSpan G (C j)) ⟨J, hJ⟩
  apply hle
  rw [← Finset.prod_attach S (edgeVariable G)]
  change (∏ e ∈ S.attach, edgeVariable G e.1) ∈ ∏ j ∈ S.attach.map f, cycleSpan G (C j)
  rw [Finset.prod_map]
  apply prod_mem_product_submodules
  intro e _
  exact subset_span ⟨e.1, hf e, rfl⟩

end CycleProducts

section BlockEstimate

open Finset Submodule Module
open scoped Pointwise

variable {V E I : Type*} {G : Graph V E}
variable [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I] [LinearOrder (Edges G)]

/-- The overlap-sensitive estimate for the coefficients of the integer graph polynomial. -/
private theorem reliabilityH_coeff_le_overlap {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    [DecidableEq I] (L : List (I ⊕ (I × I)))
    (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k) (hCover : allBlockIndices L = univ) (n : ℕ) :
    (reliabilityH G).coeff n ≤ (((L.map (cycleBlockPolynomial C)).prod).coeff n : ℤ) := by
  have hDistinct : Function.Injective C := fun j k hjk =>
    hC.independent.injective (congrArg cycleIndicator hjk)
  refine (reliabilityH_coeff_le_finrank hC hG n).trans (Int.ofNat_le.mpr ?_)
  let F := L.map (fun B => (cycleBlockPiece C B, cycleBlockPolynomial C B))
  have h1 : F.map Prod.fst = L.map (cycleBlockPiece C) := by simp [F, List.map_map, Function.comp_def]
  have h2 : F.map Prod.snd = L.map (cycleBlockPolynomial C) := by simp [F, List.map_map, Function.comp_def]
  rw [← h2]
  refine finrank_le_of_le_blockGradedProduct F ?_ ?_
  · intro B hB k
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    apply cycleBlock_generators C hC.simple hDistinct b _ k
    rintro j l rfl
    exact hL j l hb
  · have hSpan := (degreePiece_eq_deletableSquarefreePiece C hC.simple
      (independentDeletableColumns hC hG) n).le
    refine hSpan.trans ((deletableSquarefreePiece_le_cycleSubsetSum C (hC.matching hG) n).trans ?_)
    rw [h1]
    apply iSup_le
    rintro ⟨J, hJ⟩
    have hcard := (mem_powersetCard.mp hJ).2
    have hsub : J ⊆ allBlockIndices L := by rw [hCover]; exact subset_univ _
    exact (cycleProduct_le_blockGradedProduct C L hL J hsub).trans
      (le_of_eq (congrArg (blockGradedProduct (L.map (cycleBlockPiece C))) hcard))

end BlockEstimate

section LengthComparison

open Finset Polynomial

variable {V E I : Type*} {G : Graph V E} [DecidableEq I] [DecidableEq (Edges G)]

private noncomputable def lengthBlockPolynomial (C : I → Finset (Edges G))
    (B : I ⊕ (I × I)) : Polynomial ℕ :=
  ∏ j ∈ blockIndices B, singletonPolynomial (C j).card

private def blockOverlap (C : I → Finset (Edges G)) : I ⊕ (I × I) → ℕ
  | .inl _ => 0
  | .inr (j, k) => ((C j) ∩ (C k)).card

private theorem block_overlap_mul_single (a b : ℕ) :
    singletonPolynomial a * singletonPolynomial b =
      1 + monomial 1 ((a - 1) + (b - 1)) + monomial 2 ((a - 1) * (b - 1)) := by
  unfold singletonPolynomial
  simp only [add_mul, mul_add, one_mul, mul_one, monomial_mul_monomial]
  simp only [map_add]
  ac_rfl

private theorem pair_coeff_le_singletons (a b t n : ℕ) :
    (pairPolynomial a b t).coeff n ≤ (singletonPolynomial a * singletonPolynomial b).coeff n := by
  rw [block_overlap_mul_single]
  rcases n with _ | _ | _ | n <;>
    simp [pairPolynomial, coeff_add, coeff_monomial, coeff_one]
  omega

private theorem block_overlap_linear (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : t ≤ a + b - 2) :
    (pairPolynomial a b t).coeff 1 + t = (singletonPolynomial a * singletonPolynomial b).coeff 1 := by
  rw [block_overlap_mul_single]
  simp [pairPolynomial, coeff_add, coeff_monomial, coeff_one]
  omega

omit [DecidableEq (Edges G)] in
private theorem lengthBlock_of_pair (C : I → Finset (Edges G)) {j k : I} (hjk : j ≠ k) :
    lengthBlockPolynomial C (.inr (j, k)) = singletonPolynomial (C j).card *
      singletonPolynomial (C k).card := by
  simp [lengthBlockPolynomial, blockIndices, hjk]

omit [DecidableEq (Edges G)] in
private theorem lengthBlock_of_single (C : I → Finset (Edges G)) (j : I) :
    lengthBlockPolynomial C (.inl j) = singletonPolynomial (C j).card := by
  simp [lengthBlockPolynomial, blockIndices]

private theorem coeff_mul_le (p q r s : Polynomial ℕ)
    (hp : ∀ i, p.coeff i ≤ r.coeff i) (hq : ∀ i, q.coeff i ≤ s.coeff i) (i : ℕ) :
    (p * q).coeff i ≤ (r * s).coeff i := by
  simp only [coeff_mul]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul (hp _) (hq _)

private theorem coeff_overlaps_le_lengthBlocks (C : I → Finset (Edges G))
    (L : List (I ⊕ (I × I))) (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k) (n : ℕ) :
    ((L.map (cycleBlockPolynomial C)).prod).coeff n ≤
      ((L.map (lengthBlockPolynomial C)).prod).coeff n := by
  induction L generalizing n with
  | nil => simp
  | cons B L ih =>
      simp only [List.map_cons, List.prod_cons]
      apply coeff_mul_le _ _ _ _ _ (ih (fun j k h => hL j k (List.mem_cons_of_mem _ h))) n
      intro i
      cases B with
      | inl j => rw [lengthBlock_of_single]; rfl
      | inr jk =>
        obtain ⟨j, k⟩ := jk
        rw [lengthBlock_of_pair C (hL j k (List.mem_cons_self ..))]
        exact pair_coeff_le_singletons _ _ _ _

omit [DecidableEq I] in
private theorem block_overlap_coeff_zero (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) :
    (cycleBlockPolynomial C B).coeff 0 = 1 := by
  cases B with
  | inl j => simp [cycleBlockPolynomial, singletonPolynomial, coeff_add, coeff_monomial]
  | inr jk =>
    rcases jk with ⟨j, k⟩
    simp [cycleBlockPolynomial, pairPolynomial, coeff_add, coeff_monomial]

omit [DecidableEq (Edges G)] in
private theorem lengthBlock_coeff_zero (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) :
    (lengthBlockPolynomial C B).coeff 0 = 1 := by
  cases B with
  | inl j =>
    simp [lengthBlockPolynomial, blockIndices, singletonPolynomial, coeff_add, coeff_monomial]
  | inr jk =>
    obtain ⟨j, k⟩ := jk
    by_cases hjk : j = k
    · subst j
      simp [lengthBlockPolynomial, blockIndices, singletonPolynomial, coeff_add, coeff_monomial]
    · rw [lengthBlock_of_pair C hjk]
      simp [mul_coeff_zero, singletonPolynomial, coeff_add, coeff_monomial]

private theorem block_overlap_coeff_one_add (C : I → Finset (Edges G))
    (hC : ∀ j, IsSimpleCycle G (C j)) (hDistinct : Function.Injective C)
    (B : I ⊕ (I × I)) (hB : ∀ j k, B = Sum.inr (j, k) → j ≠ k) :
    (cycleBlockPolynomial C B).coeff 1 + blockOverlap C B =
      (lengthBlockPolynomial C B).coeff 1 := by
  cases B with
  | inl j => rw [lengthBlock_of_single]; rfl
  | inr jk =>
    obtain ⟨j, k⟩ := jk
    rw [lengthBlock_of_pair C (hB j k rfl)]
    apply block_overlap_linear
    · obtain ⟨n, _, e, _, he⟩ := hC j
      simp [he]
    · obtain ⟨n, _, e, _, he⟩ := hC k
      simp [he]
    · have hne : C j ≠ C k := fun h => hB j k rfl (hDistinct h)
      have hj : (C j ∩ C k).card < (C j).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h => hne ?_⟩
        exact simpleCycle_eq_of_subset (hC j) (hC k) (h ▸ inter_subset_right)
      have hk : (C j ∩ C k).card < (C k).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h => hne ?_⟩
        exact (simpleCycle_eq_of_subset (hC k) (hC j) (h ▸ inter_subset_left)).symm
      omega

private theorem list_prod_coeff_zero (L : List (Polynomial ℕ))
    (h : ∀ p ∈ L, p.coeff 0 = 1) : L.prod.coeff 0 = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp [mul_coeff_zero, h p (List.mem_cons_self ..),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem list_prod_coeff_one (L : List (Polynomial ℕ))
    (h : ∀ p ∈ L, p.coeff 0 = 1) : L.prod.coeff 1 = (L.map (fun p => p.coeff 1)).sum := by
  induction L with
  | nil => simp [coeff_one]
  | cons p L ih =>
      have hL : ∀ q ∈ L, q.coeff 0 = 1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp [mul_coeff_one, h p (List.mem_cons_self ..), list_prod_coeff_zero L hL, ih hL,
        add_comm]

private theorem coeff_one_overlap_add_sum (C : I → Finset (Edges G))
    (hC : ∀ j, IsSimpleCycle G (C j)) (hDistinct : Function.Injective C)
    (L : List (I ⊕ (I × I))) (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k) :
    ((L.map (cycleBlockPolynomial C)).prod).coeff 1 + (L.map (blockOverlap C)).sum =
      ((L.map (lengthBlockPolynomial C)).prod).coeff 1 := by
  have h0 (f : I ⊕ (I × I) → Polynomial ℕ) (hf : ∀ B, (f B).coeff 0 = 1) :
      ((L.map f).prod).coeff 1 = (L.map (fun B => (f B).coeff 1)).sum := by
    have hp0 : ∀ p ∈ L.map f, p.coeff 0 = 1 := by
      intro p hp
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hp
      exact hf B
    rw [list_prod_coeff_one _ hp0, List.map_map]
    rfl
  rw [h0 _ (block_overlap_coeff_zero C), h0 _ (lengthBlock_coeff_zero C)]
  clear h0
  induction L with
  | nil => simp
  | cons B L ih =>
      have htail : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k := fun j k h =>
        hL j k (List.mem_cons_of_mem _ h)
      have hB := block_overlap_coeff_one_add C hC hDistinct B
        (fun j k h => hL j k (h ▸ List.mem_cons_self ..))
      have ht := ih htail
      simp only [List.map_cons, List.sum_cons]
      rw [← hB, ← ht]
      ac_rfl

private theorem mem_allBlockIndices {i : I} {L : List (I ⊕ (I × I))} :
    i ∈ allBlockIndices L ↔ ∃ B ∈ L, i ∈ blockIndices B := by
  induction L with
  | nil => simp [allBlockIndices]
  | cons B L ih => simp [allBlockIndices, ih, List.mem_cons, or_and_right, exists_or]

omit [DecidableEq (Edges G)] in
private theorem lengthBlocks_eq_prod_cycles (C : I → Finset (Edges G)) (L : List (I ⊕ (I × I)))
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B))) :
    (L.map (lengthBlockPolynomial C)).prod =
      ∏ j ∈ allBlockIndices L, singletonPolynomial (C j).card := by
  induction L with
  | nil => simp [allBlockIndices]
  | cons B L ih =>
      obtain ⟨hB, hL⟩ := List.pairwise_cons.mp hDisj
      have h : Disjoint (blockIndices B) (allBlockIndices L) := by
        refine disjoint_left.mpr fun i hi his => ?_
        obtain ⟨A, hA, hiA⟩ := mem_allBlockIndices.mp his
        exact disjoint_left.mp (hB A hA) hi hiA
      simp only [List.map_cons, List.prod_cons, allBlockIndices, Finset.prod_union h, ih hL,
        lengthBlockPolynomial]

private theorem coeff_one_overlap_lt_of_nonempty (C : I → Finset (Edges G)) [Fintype I]
    (hC : ∀ j, IsSimpleCycle G (C j)) (hDistinct : Function.Injective C)
    (L : List (I ⊕ (I × I))) (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ)
    (hOverlap : ∃ j k, Sum.inr (j, k) ∈ L ∧ (C j ∩ C k).Nonempty) :
    ((L.map (cycleBlockPolynomial C)).prod).coeff 1 <
      (∏ j, singletonPolynomial (C j).card).coeff 1 := by
  obtain ⟨j, k, hjk, hpos⟩ := hOverlap
  have hle : blockOverlap C (.inr (j, k)) ≤ (L.map (blockOverlap C)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hjk)
  have hh := coeff_one_overlap_add_sum C hC hDistinct L hL
  rw [lengthBlocks_eq_prod_cycles C L hDisj, hCover] at hh
  have hpos' : 0 < blockOverlap C (.inr (j, k)) := card_pos.mpr hpos
  omega

end LengthComparison

section ReliabilityBound

open Finset Polynomial

variable {V E I : Type*} {G : Graph V E}
variable [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I]
variable [edgeDecidable : DecidableEq (Edges G)] [DecidableEq I]

/-- The overlap-sensitive upper bound and its comparison with the length-only bound
for a partition of a binary simple-cycle basis into singletons and pairs. -/
theorem graph_reliability_overlap {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hL : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ) :
    reliabilityR G = (1 - X) ^ (Fintype.card (Vertices G) - 1) * reliabilityH G ∧
      (∀ n, (reliabilityH G).coeff n ≤ (((L.map (cycleBlockPolynomial C)).prod).coeff n : ℤ)) ∧
      (∀ n, ((L.map (cycleBlockPolynomial C)).prod).coeff n ≤
        (∏ j, singletonPolynomial (C j).card).coeff n) ∧
      (((L.map (cycleBlockPolynomial C)).prod).coeff 1 +
        (L.map (fun
          | .inl _ => 0
          | .inr (j, k) => (C j ∩ C k).card)).sum =
        (∏ j, singletonPolynomial (C j).card).coeff 1) ∧
      ((∃ j k, Sum.inr (j, k) ∈ L ∧ (C j ∩ C k).Nonempty) →
        ((L.map (cycleBlockPolynomial C)).prod).coeff 1 <
          (∏ j, singletonPolynomial (C j).card).coeff 1) := by
  have hDistinct : Function.Injective C := fun j k hjk =>
    hC.independent.injective (congrArg cycleIndicator hjk)
  refine ⟨reliabilityR_factorization (Fintype.card_pos_iff.mpr hG.nonempty)
    deletable_size_bound, ?_, ?_, ?_, ?_⟩
  · intro n
    let order : LinearOrder (Edges G) :=
      LinearOrder.lift' (Fintype.equivFin (Edges G)) (Fintype.equivFin (Edges G)).injective
    have h := @reliabilityH_coeff_le_overlap V E I G _ _ _ order C hC hG _ L hL hCover n
    let orderDec : DecidableEq (Edges G) := fun a b => @LinearOrder.toDecidableEq _ order a b
    change (reliabilityH G).coeff n ≤
      (((L.map (@cycleBlockPolynomial V E I G orderDec C)).prod).coeff n : ℤ) at h
    rw [show orderDec = edgeDecidable from Subsingleton.elim _ _] at h
    exact h
  · intro n
    have h := coeff_overlaps_le_lengthBlocks C L hL n
    rwa [lengthBlocks_eq_prod_cycles C L hDisj, hCover] at h
  · have h := coeff_one_overlap_add_sum C hC.simple hDistinct L hL
    rwa [lengthBlocks_eq_prod_cycles C L hDisj, hCover] at h
  · exact coeff_one_overlap_lt_of_nonempty C hC.simple hDistinct L hL hDisj hCover

end ReliabilityBound

end D5.S3.Combinatorics.Graph.Reliability
