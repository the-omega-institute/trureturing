/- GID: D5/S3/Topology/VectorSpaces/ClosedCoboundaryRange
   generality: G
   mirror-B: D5/B/S3/Topology/VectorSpaces/ClosedCoboundaryRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite orbit coverage and continuous Banach-valued coboundaries. -/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import D5.S3.Topology.VectorSpaces.OpenMapping
public import D5.S1.Dynamics.OrbitClosure.WordBallTent
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-! Continuous coboundaries with arbitrary real normed coefficients. -/

@[expose] public noncomputable section

open Set Function
open scoped BigOperators

universe u v w

namespace D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange

variable {G : Type u} {X : Type v} {V : Type w}
variable [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The full-product coboundary operator, with positive precomposition. -/
def coboundary (α : G →* Homeomorph X X) : C(X, V) →L[ℝ] (G → C(X, V)) :=
  ContinuousLinearMap.pi fun g =>
    ContinuousMap.compCLM ℝ V ⟨α g, (α g).continuous⟩ - ContinuousLinearMap.id ℝ C(X, V)

private def averaging (J : Subgroup (Homeomorph X X)) [Fintype J] :
    C(X, V) →L[ℝ] C(X, V) :=
  (Fintype.card J : ℝ)⁻¹ • ∑ j : J,
    ContinuousMap.compCLM ℝ V ⟨(j⁻¹ : J).val, (j⁻¹ : J).val.continuous⟩

private theorem averaging_invariant (J : Subgroup (Homeomorph X X)) [Fintype J]
    (f : C(X, V)) (j : J) (x : X) :
    averaging J f (j.val x) = averaging J f x := by
  have hsum : (∑ k : J, f ((k⁻¹ : J).val (j.val x))) =
      ∑ k : J, f ((k⁻¹ : J).val x) := by
    simpa using (Function.Bijective.sum_comp (Group.mulLeft_bijective j)
      (fun k : J => f ((k⁻¹ : J).val (j.val x)))).symm
  simpa [averaging, ContinuousMap.compCLM_apply]
    using congrArg (fun y : V => (Fintype.card J : ℝ)⁻¹ • y) hsum

private def liftMean (J : Subgroup (Homeomorph X X)) [Fintype J] (r : J → G) :
    (G → C(X, V)) →L[ℝ] C(X, V) :=
  -((Fintype.card J : ℝ)⁻¹ • ∑ j : J, ContinuousLinearMap.proj (r j))

private theorem liftMean_coboundary (α : G →* Homeomorph X X)
    (J : Subgroup (Homeomorph X X)) [Fintype J] (r : J → G)
    (hr : ∀ j, α (r j) = (j⁻¹ : J).val) (f : C(X, V)) :
    liftMean J r (coboundary α f) = f - averaging J f := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  simp [liftMean, coboundary, averaging, hr, Finset.sum_sub_distrib,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, hn,
    neg_sub]

/-- A finite subgroup of the actual image that covers each point orbit gives a
continuous projection of the full cochain product onto the coboundary range.
The selected subgroup element may depend on both the group element and the point. -/
theorem isClosed_range_of_finite_orbit_cover
    (α : G →* Homeomorph X X)
    (J : Subgroup α.range) [Finite J]
    (hcover : ∀ (g : G) (x : X), ∃ j : J, α g x = j.val.val x) :
    IsClosed (Set.range (coboundary (V := V) α)) := by
  classical
  let K : Subgroup (Homeomorph X X) := J.map α.range.subtype
  have hK : Finite K := Finite.of_surjective
    (fun j : J => (⟨j.val.val, ⟨j.val, j.property, rfl⟩⟩ : K)) (by
      rintro ⟨k, j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩)
  let : Fintype K := Fintype.ofFinite K
  have hpre (k : K) : ∃ g : G, α g = (k⁻¹ : K).val := by
    obtain ⟨j, hj, he⟩ := (k⁻¹ : K).property
    exact he ▸ j.property
  choose r hr using hpre
  let L := liftMean (V := V) K r
  let T := (coboundary α).comp L
  have hfix (f : C(X, V)) : T (coboundary α f) = coboundary α f := by
    have hinv : coboundary α (averaging K f) = 0 := by
      ext g x
      obtain ⟨j, hj⟩ := hcover g x
      let k : K := ⟨j.val.val, ⟨j.val, j.property, rfl⟩⟩
      change averaging K f (α g x) - averaging K f x = 0
      rw [hj]
      exact sub_eq_zero.mpr (averaging_invariant K f k x)
    change coboundary α (liftMean K r (coboundary α f)) = _
    rw [liftMean_coboundary α K r hr, map_sub, hinv, sub_zero]
  have heq : Set.range (coboundary (V := V) α) = {c | T c = c} := by
    ext c
    constructor
    · rintro ⟨f, rfl⟩
      exact hfix f
    · intro hc
      exact ⟨L c, hc⟩
  rw [heq]
  exact isClosed_eq T.continuous continuous_id

/-- Passing to the actual image preserves closedness in the full products.
No countability of the original group is used. -/
theorem isClosed_range_iff_actual_image (α : G →* Homeomorph X X) :
    IsClosed (Set.range (coboundary (V := V) α)) ↔
      IsClosed (Set.range (coboundary (V := V) α.range.subtype)) := by
  classical
  let ρ : G → α.range := α.rangeRestrict
  have hρ : Surjective ρ := α.rangeRestrict_surjective
  let σ : α.range → G := fun a => (hρ a).choose
  have hσ (a : α.range) : ρ (σ a) = a := (hρ a).choose_spec
  let p : (α.range → C(X, V)) → (G → C(X, V)) := fun c g => c (ρ g)
  let q : (G → C(X, V)) → (α.range → C(X, V)) := fun c a => c (σ a)
  have hp : Continuous p := continuous_pi fun g => continuous_apply (ρ g)
  have hq : Continuous q := continuous_pi fun a => continuous_apply (σ a)
  have hqp (c : α.range → C(X, V)) : q (p c) = c := by
    ext a x
    simp only [q, p, hσ]
  have hd (f : C(X, V)) : p (coboundary α.range.subtype f) = coboundary α f := rfl
  have hqd (f : C(X, V)) : q (coboundary α f) = coboundary α.range.subtype f := by
    rw [← hd, hqp]
  constructor
  · intro hc
    have he : p ⁻¹' Set.range (coboundary (V := V) α) =
        Set.range (coboundary (V := V) α.range.subtype) := by
      ext c
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, by simpa only [hqd, hqp] using congrArg q hf⟩
      · rintro ⟨f, rfl⟩
        exact ⟨f, hd f⟩
    rw [← he]
    exact hc.preimage hp
  · intro hc
    have he : Set.range (coboundary (V := V) α) =
        {c | p (q c) = c} ∩ q ⁻¹' Set.range (coboundary (V := V) α.range.subtype) := by
      ext c
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨by rw [hqd, hd], ⟨f, (hqd f).symm⟩⟩
      · rintro ⟨hfix, f, hf⟩
        exact ⟨f, by rw [← hd, hf, hfix]⟩
    rw [he]
    exact (isClosed_eq (hp.comp hq) continuous_id).inter (hc.preimage hq)

#print axioms isClosed_range_iff_actual_image

end D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
