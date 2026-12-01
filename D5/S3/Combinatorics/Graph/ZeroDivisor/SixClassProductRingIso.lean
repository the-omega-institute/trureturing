/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso
   mirror-E: none(waiver:unbounded-finite-coordinate-domains)
   anchors: [mathlib/module/Mathlib.Data.ZMod.QuotientRing]
   utility: none
   digest: The six-class graph is support-preservingly isomorphic to the native zero-divisor graph of three finite domains. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne
import D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph

/-!
# The six-class graph of a product of three finite domains

The vertex map reconstructs a ring element from the nonzero coordinate values indexed
by its class. The graph isomorphism respects the support under the given ring equivalence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso

open SixClassSupportGraph (H)
open scoped BigOperators

noncomputable section

private abbrev Tag := Fin 3 ⊕ Fin 3

private def tagSupport : Tag → Finset (Fin 3)
  | .inl i => Finset.univ.erase i
  | .inr i => {i}

private theorem tag_nonempty_proper (t : Tag) :
    (tagSupport t).Nonempty ∧ tagSupport t ≠ Finset.univ := by
  have h : ∀ t, (tagSupport t).Nonempty ∧ tagSupport t ≠ Finset.univ := by decide
  exact h t

private theorem tag_injective : Function.Injective tagSupport := by
  change ∀ t u : Tag, tagSupport t = tagSupport u → t = u
  decide

private theorem exists_tag (s : Finset (Fin 3)) (hs : s.Nonempty) (hu : s ≠ Finset.univ) :
    ∃ t, tagSupport t = s := by
  have h : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ → ∃ t, tagSupport t = s := by
    decide
  exact h s hs hu

universe u v

variable {R : Type u} [CommRing R] {K : Fin 3 → Type v}
  [∀ i, CommRing (K i)]

private def fromCoordinates (s : Finset (Fin 3))
    (f : ∀ i : s, {x : K i.1 // x ≠ 0}) : ∀ i, K i :=
  fun i => if hi : i ∈ s then (f ⟨i, hi⟩).1 else 0

private theorem fromCoordinates_ne_zero (s : Finset (Fin 3))
    (f : ∀ i : s, {x : K i.1 // x ≠ 0}) (i : Fin 3) :
    fromCoordinates s f i ≠ 0 ↔ i ∈ s := by
  by_cases hi : i ∈ s
  · simp [fromCoordinates, hi, (f ⟨i, hi⟩).2]
  · simp [fromCoordinates, hi]

private theorem mem_native_support (e : R ≃+* ∀ i, K i) (x : R) (i : Fin 3) :
    i ∈ Support.support e x ↔ e x i ≠ 0 := by
  simp [Support.support, Support.coordinateSupport]

variable [∀ i, Nontrivial (K i)]

private def assemble (e : R ≃+* ∀ i, K i) (t : Tag)
    (f : ∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) : Support.Vertex R := by
  have ht := tag_nonempty_proper t
  have hmissing : ∃ j : Fin 3, j ∉ tagSupport t :=
    not_forall.mp (fun h => ht.2 (Finset.eq_univ_of_forall h))
  let j := Classical.choose hmissing
  have hj : j ∉ tagSupport t := Classical.choose_spec hmissing
  let x := fromCoordinates (tagSupport t) f
  refine ⟨e.symm x, ?_, e.symm (Pi.single j 1), ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := ht.1
    have hz : x = 0 := by simpa using congrArg e h
    exact (fromCoordinates_ne_zero _ f i).2 hi (congrFun hz i)
  · intro h
    have hz : Pi.single j (1 : K j) = 0 := by simpa using congrArg e h
    exact one_ne_zero (by simpa using congrFun hz j : (1 : K j) = 0)
  · apply e.injective
    simp only [map_mul, RingEquiv.apply_symm_apply, map_zero]
    funext k
    change x k * Pi.single j (1 : K j) k = 0
    by_cases hk : k = j
    · subst k
      have hz : x j = 0 := not_not.mp (mt (fromCoordinates_ne_zero _ f j).1 hj)
      simp [hz]
    · simp [Pi.single_eq_of_ne hk]

private theorem support_assemble (e : R ≃+* ∀ i, K i) (t : Tag)
    (f : ∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) :
    Support.support e (assemble e t f).1 = tagSupport t := by
  ext i
  rw [mem_native_support]
  change e (e.symm (fromCoordinates (tagSupport t) f)) i ≠ 0 ↔ _
  rw [RingEquiv.apply_symm_apply, fromCoordinates_ne_zero]

variable [∀ i, Fintype (K i)]

private abbrev weight (K : Fin 3 → Type*) [∀ i, Fintype (K i)] (i : Fin 3) :=
  Fintype.card (K i) - 1

private abbrev classSize (K : Fin 3 → Type*) [∀ i, Fintype (K i)] : Tag → ℕ
  | .inl i => (![weight K 1 * weight K 2, weight K 0 * weight K 2, weight K 0 * weight K 1] :
      Fin 3 → ℕ) i
  | .inr i => (![weight K 0, weight K 1, weight K 2] : Fin 3 → ℕ) i

private def classCoordinates (t : Tag) :
    Fin (classSize K t) ≃ (∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) := by
  classical
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_pi]
  simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Finset.prod_coe_sort (tagSupport t) (weight K)]
  rcases t with i | i
  · have h₀ : tagSupport (.inl 0) = {1, 2} := by decide
    have h₁ : tagSupport (.inl 1) = {0, 2} := by decide
    have h₂ : tagSupport (.inl 2) = {0, 1} := by decide
    fin_cases i <;> simp +decide [h₀, h₁, h₂, classSize, Finset.prod_insert]
  · fin_cases i <;> simp [tagSupport, classSize]

private abbrev taggedIndex :
    SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2) ≃
      (Σ t : Tag, Fin (classSize K t)) :=
  (Equiv.sumSigmaDistrib (fun t => Fin (classSize K t))).symm

private def decode (e : R ≃+* ∀ i, K i)
    (v : SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2)) :
    Support.Vertex R :=
  let w := taggedIndex (K := K) v
  assemble e w.1 (classCoordinates w.1 w.2)

private theorem support_decode (e : R ≃+* ∀ i, K i)
    (v : SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2)) :
    Support.support e (decode e v).1 = SixClassSupportGraph.support v := by
  rcases v with ⟨i, j⟩ | ⟨i, j⟩
  · exact support_assemble e (.inl i) (classCoordinates (.inl i) j)
  · exact support_assemble e (.inr i) (classCoordinates (.inr i) j)

private theorem decode_injective (e : R ≃+* ∀ i, K i) : Function.Injective (decode e) := by
  intro u v h
  apply (taggedIndex (K := K)).injective
  unfold decode at h
  revert h
  generalize taggedIndex (K := K) u = x, taggedIndex (K := K) v = y
  rcases x with ⟨t, j⟩
  rcases y with ⟨s, k⟩
  intro h
  change assemble e t (classCoordinates t j) = assemble e s (classCoordinates s k) at h
  have ht := congrArg (fun x : Support.Vertex R => Support.support e x.1) h
  simp only [support_assemble] at ht
  obtain rfl := tag_injective ht
  have he := congrArg (fun x : Support.Vertex R => e x.1) h
  simp only [assemble, RingEquiv.apply_symm_apply] at he
  have hjk : classCoordinates (K := K) t j = classCoordinates t k := by
    funext i
    exact Subtype.ext (by simpa only [fromCoordinates, dite_eq_left i.2] using congrFun he i.1)
  rw [(classCoordinates (K := K) t).injective hjk]

variable [∀ i, NoZeroDivisors (K i)]

private theorem decode_surjective (e : R ≃+* ∀ i, K i) : Function.Surjective (decode e) := by
  intro x
  have hs : (Support.support e x.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply x.2.1
    apply e.injective
    rw [map_zero]
    funext i
    have hi : i ∉ Support.support e x.1 := by simp [h]
    exact not_not.mp (mt (mem_native_support e x.1 i).2 hi)
  have hu : Support.support e x.1 ≠ Finset.univ := by
    obtain ⟨y, hy, hxy⟩ := x.2.2
    intro hall
    apply hy
    apply e.injective
    rw [map_zero]
    funext i
    have hxi : e x.1 i ≠ 0 := (mem_native_support e x.1 i).1 (hall ▸ Finset.mem_univ i)
    have hi := congrFun (congrArg e hxy) i
    simp only [map_mul, map_zero, Pi.mul_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hxi
  obtain ⟨t, ht⟩ := exists_tag _ hs hu
  let f (i : tagSupport t) : {z : K i.1 // z ≠ 0} :=
    ⟨e x.1 i.1, (mem_native_support e _ _).1 (ht ▸ i.2)⟩
  have hassemble : assemble e t f = x := by
    apply Subtype.ext
    apply e.injective
    simp only [assemble, RingEquiv.apply_symm_apply]
    funext i
    by_cases hi : i ∈ tagSupport t
    · simp [fromCoordinates, hi, f]
    · have hz : e x.1 i = 0 := not_not.mp (mt (mem_native_support e x.1 i).2 (ht ▸ hi))
      simp [fromCoordinates, hi, hz]
  refine ⟨(taggedIndex (K := K)).symm ⟨t, (classCoordinates t).symm f⟩, ?_⟩
  unfold decode
  rw [Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using hassemble

/-- Indexing each coordinate fiber by its cardinality gives a support-preserving
isomorphism from the six-class graph to the actual nonzero zero-divisor graph. -/
theorem exists_support_preserving_iso (e : R ≃+* ∀ i, K i) :
    ∃ f : H (Fintype.card (K 0) - 1) (Fintype.card (K 1) - 1) (Fintype.card (K 2) - 1) ≃g
        Support.graph R,
      ∀ v, Support.support e (f v).1 = SixClassSupportGraph.support v := by
  let f : H (weight K 0) (weight K 1) (weight K 2) ≃g Support.graph R :=
    { toEquiv := Equiv.ofBijective (decode e) ⟨decode_injective e, decode_surjective e⟩
      map_rel_iff' := by
        intro u v
        rw [SixClassSupportGraph.adj_iff_disjoint, Finset.disjoint_left]
        change (decode e u ≠ decode e v ∧ (decode e u).1 * (decode e v).1 = 0) ↔ _
        constructor
        · intro h i hu hv
          have hu' := (mem_native_support e (decode e u).1 i).1 (support_decode e u ▸ hu)
          have hv' := (mem_native_support e (decode e v).1 i).1 (support_decode e v ▸ hv)
          have hm := congrFun (congrArg e h.2) i
          simp only [map_mul, map_zero, Pi.mul_apply] at hm
          exact (mul_ne_zero hu' hv') hm
        · intro hd
          refine ⟨?_, ?_⟩
          · intro huv
            have he := congrArg (fun x : Support.Vertex R => Support.support e x.1) huv
            rw [support_decode, support_decode] at he
            have hne : (SixClassSupportGraph.support u).Nonempty := by
              rcases u with ⟨i, j⟩ | ⟨i, j⟩
              · exact (tag_nonempty_proper (.inl i)).1
              · exact (tag_nonempty_proper (.inr i)).1
            obtain ⟨i, hi⟩ := hne
            exact hd hi (he ▸ hi)
          · apply e.injective
            rw [map_mul, map_zero]
            funext i
            change e (decode e u).1 i * e (decode e v).1 i = 0
            by_cases hu : e (decode e u).1 i = 0
            · rw [hu, zero_mul]
            · have hui := (mem_native_support e (decode e u).1 i).2 hu
              rw [support_decode] at hui
              have hvi : i ∉ Support.support e (decode e v).1 := by
                rw [support_decode]
                exact hd hui
              have hv := not_not.mp (mt (mem_native_support e (decode e v).1 i).2 hvi)
              rw [hv, mul_zero] }
  exact ⟨f, support_decode e⟩

end

end D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
