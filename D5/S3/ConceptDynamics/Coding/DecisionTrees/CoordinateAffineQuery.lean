/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery
   mirror-E: none(waiver:symbolic-query-bound)
   anchors: []
   utility: none
   digest: Exact two-query identification criterion for extensions of coordinatewise affine maps. -/

import D5.S3.Algebra.FiniteRings.AffineOppositeRecovery

/-! Omega original.

# Two adaptive evaluations of coordinate-affine extensions
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery

open D5.S3.Algebra.FiniteRings.AffineOppositeRecovery (Family evaluate)
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

variable {I K : Type*} [Field K]

/-- The coordinatewise affine maps as functions on the full product. -/
def coordinateAffineMaps : Set ((I → K) → (I → K)) :=
  Set.range (evaluate : Family I K → _)

/-- The actual transcript of whole-point evaluations of an unknown map. -/
def observe (tree : PassiveProtocol (I → K) (fun _ => I → K))
    (f : (I → K) → (I → K)) : List (Σ _ : I → K, I → K) :=
  runPassiveProtocol (fun x g => g x) tree f

private theorem scalar_at_endpoints (f : K →ᵃ[K] K) (t : K) :
    f t = AffineMap.lineMap (f 0) (f 1) t := by
  simpa [AffineMap.lineMap_apply_ring'] using
    f.apply_lineMap (0 : K) 1 t

private theorem endpoint_identifies {f g : (I → K) → (I → K)}
    (hf : f ∈ coordinateAffineMaps) (hg : g ∈ coordinateAffineMaps)
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : f = g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  funext x i
  have e₀ : F i 0 = G i 0 := congrFun h₀ i
  have e₁ : F i 1 = G i 1 := congrFun h₁ i
  change F i (x i) = G i (x i)
  rw [scalar_at_endpoints (F i), scalar_at_endpoints (G i), e₀, e₁]

private theorem const_mem (y : I → K) : (fun _ => y) ∈ coordinateAffineMaps :=
  ⟨fun i => AffineMap.const K K (y i), rfl⟩

private theorem interpolate (x x' y y' : I → K) (h : ∀ i, x i ≠ x' i) :
    ∃ g ∈ coordinateAffineMaps, g x = y ∧ g x' = y' := by
  let parameter (i : I) : K →ᵃ[K] K :=
    AffineMap.lineMap (-x i / (x' i - x i)) ((1 - x i) / (x' i - x i))
  let F : Family I K := fun i => (AffineMap.lineMap (y i) (y' i)).comp (parameter i)
  have hn (i : I) (t : K) : parameter i t = (t - x i) / (x' i - x i) := by
    simp only [parameter, AffineMap.lineMap_apply_ring']
    rw [← sub_div, ← mul_div_assoc, ← add_div]
    congr 1
    ring
  refine ⟨evaluate F, ⟨F, rfl⟩, ?_, ?_⟩
  · funext i
    simp [evaluate, F, hn]
  · funext i
    simp [evaluate, F, hn, sub_ne_zero.mpr (h i).symm]

private theorem same_coordinate_collision (x x' y : I → K) (i : I) (hi : x i = x' i) :
    ∃ g ∈ coordinateAffineMaps, g x = y ∧ g x' = y ∧ g ≠ fun _ => y := by
  classical
  let F : Family I K := fun j => if j = i then
    AffineMap.lineMap (y j - x j) (y j - x j + 1)
    else AffineMap.const K K (y j)
  have eval_at (z : I → K) (j : I) :
      evaluate F z j = if j = i then z i + (y i - x i) else y j := by
    by_cases hj : j = i
    · subst j
      simp [evaluate, F, AffineMap.lineMap_apply_ring']
    · simp [evaluate, F, hj]
  refine ⟨evaluate F, ⟨F, rfl⟩, ?_, ?_, ?_⟩
  · funext j
    by_cases hj : j = i
    · subst j
      rw [eval_at]
      simp
    · simp [eval_at, hj]
  · funext j
    by_cases hj : j = i
    · subst j
      rw [eval_at]
      simp [← hi]
    · simp [eval_at, hj]
  · intro he
    have hs := congrFun (congrFun he (fun j => x j + 1)) i
    rw [eval_at, ite_eq_left rfl] at hs
    have : (1 : K) = 0 := by
      linear_combination hs
    exact one_ne_zero this

omit [Field K] in
private theorem two_trace_eq
    {p q : I → K} {f g : (I → K) → (I → K)}
    (branch : (I → K) → PassiveProtocol (I → K) (fun _ => I → K))
    (next : (I → K) → PassiveProtocol (I → K) (fun _ => I → K))
    (hbranch : branch (f p) = .query q next)
    (h₁ : f p = g p) (h₂ : f q = g q)
    (hlen : (observe (.query p branch) f).length ≤ 2) :
    observe (.query p branch) f = observe (.query p branch) g := by
  have hstop : next (f q) = .stop := by
    simp only [observe, runPassiveProtocol, hbranch, List.length_cons] at hlen
    cases ht : next (f q) with
    | stop => rfl
    | query r more =>
      simp [ht, runPassiveProtocol] at hlen
  simp only [observe, runPassiveProtocol, ← h₁, hbranch, ← h₂, hstop]

private theorem extension_collision {C : Set ((I → K) → (I → K))}
    (hC : coordinateAffineMaps ⊆ C) {f : (I → K) → (I → K)}
    (hf : f ∈ C) (hnf : f ∉ coordinateAffineMaps)
    (tree : PassiveProtocol (I → K) (fun _ => I → K))
    (budget : ∀ g ∈ C, (observe tree g).length ≤ 2) :
    ∃ g ∈ C, ∃ h ∈ C, observe tree g = observe tree h ∧ g ≠ h := by
  classical
  cases tree with
  | stop =>
    exact ⟨f, hf, fun _ => 0, hC (const_mem 0), rfl, fun e => hnf (e ▸ const_mem 0)⟩
  | query p branch =>
    cases hnext : branch (f p) with
    | stop =>
      let g : (I → K) → (I → K) := fun _ => f p
      have hg : g ∈ coordinateAffineMaps := const_mem _
      refine ⟨f, hf, g, hC hg, ?_, fun e => hnf (e ▸ hg)⟩
      simp [observe, runPassiveProtocol, g, hnext]
    | query q next =>
      by_cases diff : ∀ i, p i ≠ q i
      · obtain ⟨g, hg, hpg, hqg⟩ := interpolate p q (f p) (f q) diff
        exact ⟨f, hf, g, hC hg,
          two_trace_eq branch next hnext hpg.symm hqg.symm (budget f hf),
          fun e => hnf (e ▸ hg)⟩
      · push Not at diff
        obtain ⟨i, hi⟩ := diff
        obtain ⟨g, hg, hpg, hqg, hdiff⟩ := same_coordinate_collision p q (f p) i hi
        let h : (I → K) → (I → K) := fun _ => f p
        have hh : h ∈ coordinateAffineMaps := const_mem _
        exact ⟨g, hC hg, h, hC hh, two_trace_eq branch next
          (hpg.symm ▸ hnext) hpg hqg (budget g (hC hg)), hdiff⟩

/-- A class containing the coordinatewise affine maps is identifiable in two whole-point
evaluations precisely when it is the coordinatewise affine class. The budget is on actual runs. -/
theorem two_queries_iff (C : Set ((I → K) → (I → K))) (hC : coordinateAffineMaps ⊆ C) :
    (∃ tree : PassiveProtocol (I → K) (fun _ => I → K),
      (∀ f ∈ C, (observe tree f).length ≤ 2) ∧ Set.InjOn (observe tree) C) ↔
    C = coordinateAffineMaps := by
  constructor
  · rintro ⟨tree, budget, hinj⟩
    refine Set.Subset.antisymm (fun f hf => ?_) hC
    by_contra hn
    obtain ⟨g, hg, h, hh, htrace, hne⟩ := extension_collision hC hf hn tree budget
    exact hne (hinj hg hh htrace)
  · rintro rfl
    let tree : PassiveProtocol (I → K) (fun _ => I → K) :=
      .query 0 fun _ => .query 1 fun _ => .stop
    refine ⟨tree, fun f _ => by simp [tree, observe, runPassiveProtocol], ?_⟩
    intro f hf g hg eq
    have values := congrArg (List.map (fun a : Σ _ : I → K, I → K => a.2)) eq
    simp [tree, observe, runPassiveProtocol] at values
    exact endpoint_identifies hf hg values.1 values.2

end D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
