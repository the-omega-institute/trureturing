/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Core dart and transition transport under endpoint relabeling. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Classification
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.CoreSupport

/-! The orientation of a dart must be reversed when sorting its relabeled endpoints
reverses the order of its two ends. Both orientations of every loop remain distinct. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

variable {n : ℕ}

/-- Tail and reverse on the occurrence-indexed darts of an endpoint list. -/
def indexedTail (es : Fin n → Fin 4 × Fin 4) (a : Fin n × Fin 2) : Fin 4 :=
  if a.2 = 0 then (es a.1).1 else (es a.1).2

def indexedReverse (a : Fin n × Fin 2) : Fin n × Fin 2 := (a.1, 1-a.2)

def indexedDegree (es : Fin n → Fin 4 × Fin 4) (v : Fin 4) : ℕ :=
  (Finset.univ.filter fun a => indexedTail es a = v).card

private def orientRelabel (c : Core) (τ : Equiv.Perm (Fin 4)) :
    Edge c × Fin 2 ≃ Edge c × Fin 2 where
  toFun a := (a.1, if τ (ends c a.1).1 ≤ τ (ends c a.1).2 then a.2 else 1-a.2)
  invFun a := (a.1, if τ (ends c a.1).1 ≤ τ (ends c a.1).2 then a.2 else 1-a.2)
  left_inv := by
    rintro ⟨e, o⟩
    by_cases h : τ (ends c e).1 ≤ τ (ends c e).2
    · simp [h]
    · simp [h]
  right_inv := by
    rintro ⟨e, o⟩
    by_cases h : τ (ends c e).1 ≤ τ (ends c e).2
    · simp [h]
    · simp [h]

/-- The edge equivalence extends to both directed orientations, sorting the
relabeled endpoints and flipping the dart orientation where required. -/
def coreDartRelabel (c : Core) (τ : Equiv.Perm (Fin 4)) (σ : Edge c ≃ Fin n) :
    Dart c ≃ Fin n × Fin 2 :=
  (dartEquiv c).symm.trans ((orientRelabel c τ).trans (Equiv.prodCongr σ (Equiv.refl _)))

@[simp] theorem coreDartRelabel_edge (c : Core) (τ : Equiv.Perm (Fin 4))
    (σ : Edge c ≃ Fin n) (a : Dart c) :
    (coreDartRelabel c τ σ a).1 = σ (dartEdge c a) := rfl

theorem coreDartRelabel_tail (c : Core) (τ : Equiv.Perm (Fin 4))
    (σ : Edge c ≃ Fin n) (es : Fin n → Fin 4 × Fin 4)
    (he : ∀ e, es (σ e) = relabelEdge τ (ends c e)) (a : Dart c) :
    indexedTail es (coreDartRelabel c τ σ a) = τ (tail c a) := by
  obtain ⟨⟨e, o⟩, rfl⟩ := (dartEquiv c).surjective a
  change indexedTail es (coreDartRelabel c τ σ (dart c e o)) = τ (tail c (dart c e o))
  have hlabel : coreDartRelabel c τ σ (dart c e o) =
      (σ e, if τ (ends c e).1 ≤ τ (ends c e).2 then o else 1-o) := by
    change coreDartRelabel c τ σ (dartEquiv c (e,o)) = _
    simp [coreDartRelabel, orientRelabel]
  rw [hlabel]
  have hed := congrArg Prod.fst ((dartEquiv c).left_inv (e, o))
  have hor := congrArg Prod.snd ((dartEquiv c).left_inv (e, o))
  change dartEdge c (dart c e o) = e at hed
  change orientation c (dart c e o) = o at hor
  rw [tail, hed, hor]
  by_cases h : τ (ends c e).1 ≤ τ (ends c e).2
  · by_cases ho : o = 0 <;> simp [indexedTail, h, ho, he, relabelEdge]
  · have h' := le_of_not_ge h
    fin_cases o <;>
      simp [indexedTail, h, he, relabelEdge, min_eq_right h', max_eq_left h']

theorem coreDartRelabel_reverse (c : Core) (τ : Equiv.Perm (Fin 4))
    (σ : Edge c ≃ Fin n) (a : Dart c) :
    coreDartRelabel c τ σ (reverse c a) = indexedReverse (coreDartRelabel c τ σ a) := by
  obtain ⟨⟨e, o⟩, rfl⟩ := (dartEquiv c).surjective a
  have hed := congrArg Prod.fst ((dartEquiv c).left_inv (e, o))
  have hor := congrArg Prod.snd ((dartEquiv c).left_inv (e, o))
  change dartEdge c (dart c e o) = e at hed
  change orientation c (dart c e o) = o at hor
  change coreDartRelabel c τ σ (reverse c (dart c e o)) =
    indexedReverse (coreDartRelabel c τ σ (dart c e o))
  rw [reverse, hed, hor]
  have h (p : Fin 2) : coreDartRelabel c τ σ (dart c e p) =
      (σ e, if τ (ends c e).1 ≤ τ (ends c e).2 then p else 1-p) := by
    change coreDartRelabel c τ σ (dartEquiv c (e,p)) = _
    simp [coreDartRelabel, orientRelabel]
  rw [h, h]
  by_cases ho : τ (ends c e).1 ≤ τ (ends c e).2 <;> simp [indexedReverse, ho]

/-- The relabeling preserves the entire incidence count, including loops. -/
theorem coreDartRelabel_degree (c : Core) (τ : Equiv.Perm (Fin 4))
    (σ : Edge c ≃ Fin n) (es : Fin n → Fin 4 × Fin 4)
    (he : ∀ e, es (σ e) = relabelEdge τ (ends c e)) (v : Fin 4) :
    indexedDegree es (τ v) = degree c v := by
  classical
  unfold indexedDegree degree
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact ((coreDartRelabel c τ σ).subtypeEquiv (fun a => by
    rw [coreDartRelabel_tail c τ σ es he]
    exact τ.injective.eq_iff.symm)).symm

/-- The rational finite-core transition is invariant under the complete dart
relabeling. Its denominator is the incidence count at the newly labeled head. -/
theorem coreDartRelabel_transition (c : Core) (τ : Equiv.Perm (Fin 4))
    (σ : Edge c ≃ Fin n) (es : Fin n → Fin 4 × Fin 4)
    (he : ∀ e, es (σ e) = relabelEdge τ (ends c e)) (a b : Dart c) :
    transitionReal c a b =
      if indexedTail es (indexedReverse (coreDartRelabel c τ σ a)) =
          indexedTail es (coreDartRelabel c τ σ b) ∧
          coreDartRelabel c τ σ b ≠ indexedReverse (coreDartRelabel c τ σ a) then
        1 / ((indexedDegree es (indexedTail es (indexedReverse (coreDartRelabel c τ σ a))) : ℝ) - 1)
      else 0 := by
  simp only [← coreDartRelabel_reverse c τ σ a, coreDartRelabel_tail c τ σ es he,
    coreDartRelabel_degree c τ σ es he, Equiv.apply_eq_iff_eq]
  change ((transition c a b : ℚ) : ℝ) = _
  by_cases h : tail c (reverse c a) = tail c b ∧ b ≠ reverse c a
  · simp [transition, head, h]
  · simp [transition, head, h]

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
