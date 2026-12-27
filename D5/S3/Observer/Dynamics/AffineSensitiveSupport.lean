/- GID: D5/S3/Observer/Dynamics/AffineSensitiveSupport
   generality: G
   mirror-B: D5/B/S3/Observer/Dynamics/AffineSensitiveSupport
   mirror-E: none(waiver:symbolic-action-criterion)
   anchors: []
   utility: none
   digest: Exact sensitive-coordinate behavior and stability under coordinatewise affine actions. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
import D5.S3.Observer.Separation.CapacitySensitiveSupport
import D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality

/-! Coordinatewise affine separation and stable coordinate projections. -/

set_option autoImplicit false

namespace D5.S3.Observer.Dynamics.AffineSensitiveSupport

open D5.S3.Algebra.FiniteRings.AffineOppositeRecovery (Family evaluate)
open D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery (coordinateAffineMaps)
open D5.S3.Observer.Separation.CapacitySensitiveSupport
  (sensitive dependsOn_iff_sensitive_subset)
open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality (runWord)

variable {I K Y : Type*} [Field K]

private theorem action_agrees (F : Family I K) {s : Set I} {x y : I → K}
    (h : Set.EqOn x y s) : Set.EqOn (evaluate F x) (evaluate F y) s :=
  fun i hi => congrArg (F i) (h hi)

private theorem sends_sensitive_pair (x y p q : I → K) (i : I)
    (hxy : x i ≠ y i) (hpq : ∀ j, j ≠ i → p j = q j) :
    ∃ F : Family I K, evaluate F x = p ∧ evaluate F y = q := by
  classical
  let step : K := (q i - p i) / (y i - x i)
  let off : K := p i - x i * step
  let F : Family I K := fun j ↦
    if j = i then AffineMap.lineMap off (off + step) else AffineMap.const K K (p j)
  have eval_i (z : I → K) : evaluate F z i = z i * step + off := by
    simp [evaluate, F, AffineMap.lineMap_apply_ring']
  refine ⟨F, ?_, ?_⟩
  · funext j
    by_cases hj : j = i
    · subst j
      rw [eval_i]
      simp [off]
    · simp [evaluate, F, hj]
  · funext j
    by_cases hj : j = i
    · subst j
      rw [eval_i]
      have hs : (y i - x i) * step = q i - p i := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.symm)
      rw [show y i * step + off = p i + (y i - x i) * step by
        dsimp [off]
        ring, hs]
      abel
    · simpa [evaluate, F, hj] using hpq j hj

/-- Agreement on sensitive coordinates is equivalent both to agreement after
every coordinatewise affine action and to agreement after every finite word. -/
theorem action_word_iff [Finite I] (r : (I → K) → Y) (x y : I → K) :
    ((∀ F : Family I K, r (evaluate F x) = r (evaluate F y)) ↔
      ∀ i ∈ sensitive r, x i = y i) ∧
    ((∀ w : List (Family I K), r (runWord evaluate w x) = r (runWord evaluate w y)) ↔
      ∀ i ∈ sensitive r, x i = y i) := by
  have support := (dependsOn_iff_sensitive_subset r (sensitive r)).mpr subset_rfl
  have one :
      (∀ F : Family I K, r (evaluate F x) = r (evaluate F y)) ↔
        Set.EqOn x y (sensitive r) := by
    constructor
    · intro h i hi
      by_contra hxy
      obtain ⟨p, q, hpq, hdiff⟩ := hi
      obtain ⟨F, hx, hy⟩ := sends_sensitive_pair x y p q i hxy hpq
      exact hdiff (hx ▸ hy ▸ h F)
    · intro h F
      exact support (fun i hi => action_agrees F h hi)
  refine ⟨one, ?_⟩
  constructor
  · intro h
    exact one.mp (fun F => h [F])
  · intro h
    have preserves (word : List (Family I K)) {u v : I → K}
        (h : Set.EqOn u v (sensitive r)) :
        Set.EqOn (runWord evaluate word u) (runWord evaluate word v) (sensitive r) := by
      induction word generalizing u v with
      | nil => exact h
      | cons F rest ih => exact ih (action_agrees F h)
    intro w
    exact support (fun i hi => preserves w h hi)

/-- For a monoid containing all coordinatewise affine actions, stability of the
readout kernel is equivalent to injective labeling of the sensitive projection
and preservation of that projection's fibers by the monoid. -/
theorem stable_iff [Finite I] (r : (I → K) → Y)
    (M : Submonoid (Function.End (I → K)))
    (hM : coordinateAffineMaps ⊆ (M : Set (Function.End (I → K)))) :
    (∀ f ∈ M, Function.FactorsThrough (r ∘ f) r) ↔
      ∃ label : (sensitive r → K) → Y, Function.Injective label ∧
        r = label ∘ (fun x i => x i.val) ∧
        ∀ f ∈ M, Function.FactorsThrough (fun (x : I → K) (i : sensitive r) => f x i.val)
          (fun (x : I → K) (i : sensitive r) => x i.val) := by
  classical
  let extend (u : sensitive r → K) (i : I) : K :=
    if hi : i ∈ sensitive r then u ⟨i, hi⟩ else 0
  have restrict_extend (u : sensitive r → K) (i : sensitive r) :
      extend u i.val = u i := by simp [extend]
  have support := (dependsOn_iff_sensitive_subset r (sensitive r)).mpr subset_rfl
  constructor
  · intro stable
    have recover {x y : I → K} (h : r x = r y) :
        Set.EqOn x y (sensitive r) := by
      apply (action_word_iff r x y).1.mp
      intro F
      exact stable _ (hM ⟨F, rfl⟩) h
    refine ⟨r ∘ extend, ?_, ?_, ?_⟩
    · intro u v h
      funext i
      simpa only [restrict_extend] using
        (recover h) (show i.val ∈ sensitive r from i.property)
    · funext x
      exact support (fun i hi => (restrict_extend (fun j => x j.val) ⟨i, hi⟩).symm)
    · intro f hf x y he
      have h := stable f hf (support (fun i hi => congrFun he ⟨i, hi⟩))
      funext i
      exact recover h i.property
  · rintro ⟨label, label_inj, hr, preserves⟩ f hf x y h
    rw [hr] at h ⊢
    exact congrArg label (preserves f hf (label_inj h))

end D5.S3.Observer.Dynamics.AffineSensitiveSupport
