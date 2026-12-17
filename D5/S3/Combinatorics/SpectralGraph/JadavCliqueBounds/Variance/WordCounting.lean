/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Pi]
   utility: none
   digest: Counting contributing pairs of words by their vertex labels. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordSupport
import Mathlib.Data.Fintype.Pi

/-! Counting contributing pairs of words by their vertex labels. -/

open Matrix Finset
open scoped BigOperators unitInterval

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem multiplicity_pos_iff {k : ℕ} (w : Fin k → Edge V) (e : Edge V) :
    0 < multiplicity w e ↔ ∃ i, w i = e := by
  simp [multiplicity, Finset.card_pos, Finset.Nonempty]

theorem sum_multiplicity {k : ℕ} (w : Fin k → Edge V) :
    ∑ e, multiplicity w e = k := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Edge V))) (f := w) (fun _ _ ↦ mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro e _
  unfold multiplicity
  apply congrArg Finset.card
  ext i
  simp

theorem pairEdges_card_le {k : ℕ} (w z : Fin k → Edge V)
    (h : ∀ e, multiplicity w e + multiplicity z e ≠ 1) :
    (pairEdges w z).card ≤ k := by
  have hb (e : Edge V) (he : e ∈ pairEdges w z) :
      2 ≤ multiplicity w e + multiplicity z e := by
    simp only [pairEdges, mem_union, mem_image, mem_univ, true_and] at he
    rcases he with hw | hz
    · have := (multiplicity_pos_iff w e).mpr hw
      specialize h e
      omega
    · have := (multiplicity_pos_iff z e).mpr hz
      specialize h e
      omega
  have hsum : 2 * (pairEdges w z).card ≤ 2 * k := calc
    2 * (pairEdges w z).card = ∑ _e ∈ pairEdges w z, (2 : ℕ) := by
      simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ pairEdges w z, (multiplicity w e + multiplicity z e) :=
      Finset.sum_le_sum hb
    _ ≤ ∑ e, (multiplicity w e + multiplicity z e) :=
      Finset.sum_le_sum_of_subset (subset_univ _)
    _ = 2 * k := by rw [sum_add_distrib, sum_multiplicity, sum_multiplicity, two_mul]
  omega

theorem pair_nonzero_support (p : I) (M : Edge V → Matrix V V ℝ)
    (hM : EdgeSupported M) {k : ℕ} (w z : Fin k → Edge V)
    (h : (trace (wordMatrix M w) * trace (wordMatrix M z)) *
      pairWeight p (multiplicity w) (multiplicity z) ≠ 0) :
    (edgeVertices (pairEdges w z)).card ≤ k + 1 := by
  have hweight := right_ne_zero_of_mul h
  have hshared : ∃ a b, w a = z b := by
    by_contra hn
    apply hweight
    apply pairWeight_eq_zero_of_disjoint
    intro e
    by_cases he : multiplicity w e = 0
    · exact Or.inl he
    · right
      by_contra hz
      obtain ⟨a, ha⟩ := (multiplicity_pos_iff w e).mp (Nat.pos_of_ne_zero he)
      obtain ⟨b, hb⟩ := (multiplicity_pos_iff z e).mp (Nat.pos_of_ne_zero hz)
      exact hn ⟨a, b, ha.trans hb.symm⟩
  have he := pairEdges_card_le w z fun e he ↦ hweight
    (pairWeight_eq_zero_of_singleton p _ _ e he)
  have hc := pair_support_connected M hM w z
    (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    (right_ne_zero_of_mul (left_ne_zero_of_mul h)) hshared
  exact (supportGraph_vertex_bound _ hc).trans (Nat.add_le_add_right he 1)

/-- Orient the two slots of an unordered edge by the vertex order. -/
def orderedEndpoint {n : ℕ} (e : Edge (Fin n)) (b : Bool) : Fin n :=
  if b then max e.val.out.1 e.val.out.2 else min e.val.out.1 e.val.out.2

theorem orderedEndpoint_mk {n : ℕ} (e : Edge (Fin n)) :
    s(orderedEndpoint e false, orderedEndpoint e true) = e.val := by
  have he : s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq
  by_cases h : e.val.out.1 ≤ e.val.out.2
  · simpa [orderedEndpoint, min_eq_left h, max_eq_right h] using he
  · rw [Sym2.eq_swap] at he
    have h' := le_of_not_ge h
    simpa [orderedEndpoint, min_eq_right h', max_eq_left h'] using he

abbrev EndpointSlots (k : ℕ) := (Fin k ⊕ Fin k) × Bool

def pairEndpoints {n k : ℕ} (w z : Fin k → Edge (Fin n))
    (i : EndpointSlots k) : Fin n :=
  orderedEndpoint (Sum.elim w z i.1) i.2

theorem pairEndpoints_injective {n k : ℕ} :
    Function.Injective (fun w : (Fin k → Edge (Fin n)) × (Fin k → Edge (Fin n)) ↦
      pairEndpoints w.1 w.2) := by
  intro w z h
  have left (i : Fin k) (b : Bool) :
      orderedEndpoint (w.1 i) b = orderedEndpoint (z.1 i) b :=
    congrFun h (Sum.inl i, b)
  have right (i : Fin k) (b : Bool) :
      orderedEndpoint (w.2 i) b = orderedEndpoint (z.2 i) b :=
    congrFun h (Sum.inr i, b)
  apply Prod.ext
  · funext i
    apply Subtype.ext
    rw [← orderedEndpoint_mk (w.1 i), ← orderedEndpoint_mk (z.1 i), left, left]
  · funext i
    apply Subtype.ext
    rw [← orderedEndpoint_mk (w.2 i), ← orderedEndpoint_mk (z.2 i), right, right]

theorem pairEndpoints_mem {n k : ℕ} (w z : Fin k → Edge (Fin n))
    (i : EndpointSlots k) : pairEndpoints w z i ∈ edgeVertices (pairEdges w z) := by
  rcases i with ⟨i, b⟩
  have he (e : Edge (Fin n)) : orderedEndpoint e b ∈ e.val := by
    rw [← orderedEndpoint_mk e, Sym2.mem_iff]
    cases b <;> simp
  cases i with
  | inl i => exact mem_edgeVertices.mpr ⟨w i, by simp [pairEdges], he (w i)⟩
  | inr i => exact mem_edgeVertices.mpr ⟨z i, by simp [pairEdges], he (z i)⟩

abbrev endpointImage {D : Type*} [Fintype D] {n : ℕ} (x : D → Fin n) : Finset (Fin n) :=
  univ.image x

/-- Each slot records the index of its equality class in the finite image.
    The label function records the original vertex of each such class. -/
def endpointEncoding {D : Type*} [Fintype D] {n m : ℕ} (hn : 0 < n)
    (x : D → Fin n) (h : (endpointImage x).card ≤ m) :
    (D → Fin m) × (Fin m → Fin n) :=
  let S := endpointImage x
  let eqv := S.equivFin
  (fun i ↦ Fin.castLE h (eqv ⟨x i, mem_image_of_mem _ (mem_univ _)⟩),
   fun j ↦ if hj : j.val < S.card then (eqv.symm ⟨j.val, hj⟩).val else ⟨0, hn⟩)

theorem endpointEncoding_decode {D : Type*} [Fintype D] {n m : ℕ} (hn : 0 < n)
    (x : D → Fin n) (h : (endpointImage x).card ≤ m) (i : D) :
    (endpointEncoding hn x h).2 ((endpointEncoding hn x h).1 i) = x i := by
  unfold endpointEncoding
  dsimp only
  simp only [Fin.val_castLE]
  rw [dite_eq_left (Fin.isLt _)]
  simp

theorem count_surviving_pairs {n : ℕ} (hn : 0 < n) (p : I) (k : ℕ)
    (M : Edge (Fin n) → Matrix (Fin n) (Fin n) ℝ) (hM : EdgeSupported M) :
    let weight := fun wz : (Fin k → Edge (Fin n)) × (Fin k → Edge (Fin n)) ↦
      (trace (wordMatrix M wz.1) * trace (wordMatrix M wz.2)) *
        pairWeight p (multiplicity wz.1) (multiplicity wz.2)
    (univ.filter fun wz ↦ weight wz ≠ 0).card ≤ (k+1)^(4*k) * n^(k+1) := by
  intro weight
  let T := univ.filter fun wz ↦ weight wz ≠ 0
  have hcard (wz : T) : (endpointImage (pairEndpoints wz.val.1 wz.val.2)).card ≤ k+1 := by
    refine le_trans (card_le_card ?_) (pair_nonzero_support p M hM wz.val.1 wz.val.2 ?_)
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact pairEndpoints_mem _ _ i
    · exact (mem_filter.mp wz.property).2
  let encode (wz : T) := endpointEncoding hn (pairEndpoints wz.val.1 wz.val.2) (hcard wz)
  have hinj : Function.Injective encode := by
    intro w z he
    apply Subtype.ext
    apply pairEndpoints_injective
    funext i
    have hw := endpointEncoding_decode hn _ (hcard w) i
    have hz := endpointEncoding_decode hn _ (hcard z) i
    exact hw.symm.trans ((congrArg (fun c ↦ c.2 (c.1 i)) he).trans hz)
  have hslots : Fintype.card (EndpointSlots k) = 4*k := by
    simp [Fintype.card_prod, Fintype.card_sum]
    omega
  simpa only [T, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    hslots, Fintype.card_fin] using Fintype.card_le_of_injective encode hinj

end
end Jadav42427
