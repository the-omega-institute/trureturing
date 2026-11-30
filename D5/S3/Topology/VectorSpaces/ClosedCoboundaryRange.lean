/- GID: D5/S3/Topology/VectorSpaces/ClosedCoboundaryRange
   generality: G
   mirror-B: D5/B/S3/Topology/VectorSpaces/ClosedCoboundaryRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed Banach-valued coboundaries and finite actual orbit coverage. -/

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

/-! Continuous coboundaries with arbitrary real Banach coefficients.

The scalar word-ball obstruction is due to Petković, as cited in
Library/Topology/petkovic2026cohomology.md. The Banach retraction, actual-image
transport and closed-range classification are a repository synthesis. -/

@[expose] public noncomputable section

open Set Function Topology
open scoped BigOperators Pointwise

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
private theorem isClosed_range_of_finite_orbit_cover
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
private theorem isClosed_range_iff_actual_image (α : G →* Homeomorph X X) :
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
        exact ⟨by change p (q (coboundary α f)) = _; rw [hqd, hd],
          ⟨f, (hqd f).symm⟩⟩
      · rintro ⟨hfix, f, hf⟩
        exact ⟨f, by rw [← hd, hf, hfix]⟩
    rw [he]
    exact (isClosed_eq (hp.comp hq) continuous_id).inter (hc.preimage hq)

/-- The scalar tent supplies an obstruction for every nontrivial real normed
coefficient space. The distance bound quantifies over all invariant functions. -/
private theorem exists_banach_tent [Nontrivial V] [MulAction G X]
    (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (hcont : ∀ g : G, Continuous (fun x : X => g • x))
    (hinf : (Set.range (MulAction.toPermHom G X)).Infinite)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ U : C(X, V),
      (∀ s ∈ S, ‖U.comp ⟨fun x => s • x, hcont s⟩ - U‖ ≤ 1 / (R : ℝ)) ∧
      ∀ v : C(X, V), (∀ g : G, ∀ x : X, v (g • x) = v x) →
        (1 / 2 : ℝ) ≤ ‖U - v‖ := by
  obtain ⟨u, x₀, g₀, _, huone, huzero, hdef, hdist⟩ :=
    D5.S1.Dynamics.OrbitClosure.WordBallTent.exists_continuous_wordBall_tent
      S hsym hS hcont hinf R hR
  obtain ⟨e, he⟩ := exists_norm_eq V (c := 1) zero_le_one
  obtain ⟨φ, hφ, hφe⟩ := exists_dual_vector ℝ e (by rw [he]; norm_num)
  let U : C(X, V) := u • ContinuousMap.const X e
  let Q : C(X, V) →L[ℝ] C(X, ℝ) := φ.compLeftContinuous ℝ X
  have hQU : Q U = u := by
    ext x
    change φ (u x • e) = u x
    rw [map_smul, hφe]
    simp [he]
  have hQnorm (f : C(X, V)) : ‖Q f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    calc
      ‖φ (f x)‖ ≤ ‖φ‖ * ‖f x‖ := φ.le_opNorm _
      _ ≤ ‖f‖ := by simpa [hφ] using f.norm_coe_le_norm x
  refine ⟨U, ?_, ?_⟩
  · intro s hs
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    change ‖u (s • x) • e - u x • e‖ ≤ _
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact hdef s hs x
  · intro v hv
    have hvQ : ∀ g : G, ∀ x : X, Q v (g • x) = Q v x := by
      intro g x
      change φ (v (g • x)) = φ (v x)
      rw [hv]
    calc
      (1 / 2 : ℝ) ≤ ‖u - Q v‖ := hdist (Q v) hvQ
      _ = ‖Q (U - v)‖ := by rw [map_sub, hQU]
      _ ≤ ‖U - v‖ := hQnorm _

/-- Closedness gives a finite-coordinate estimate modulo the full invariant
space. The range subtype, rather than the ambient product, carries the Baire
argument. -/
private theorem exists_finite_defect_control [Countable G] [CompleteSpace V]
    (α : G →* Homeomorph X X)
    (hc : IsClosed (Set.range (coboundary (V := V) α))) :
    ∃ S : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ f : C(X, V), (∀ g ∈ S, ‖coboundary α f g‖ < ε) →
        ∃ v : C(X, V), coboundary α v = 0 ∧ ‖f - v‖ < (1 / 4 : ℝ) := by
  classical
  let B := (coboundary (V := V) α).range
  let d : C(X, V) →L[ℝ] B := (coboundary α).rangeRestrict
  have hB : IsClosed (B : Set (G → C(X, V))) := hc
  let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace B :=
    hB.isCompletelyPseudoMetrizableSpace
  have hsurj : Surjective d := by
    rintro ⟨c, f, hf⟩
    exact ⟨f, Subtype.ext hf⟩
  have hnon : ¬ IsMeagre (Set.range d) := by
    rw [hsurj.range_eq]
    exact not_isMeagre_of_isOpen isOpen_univ ⟨0, Set.mem_univ _⟩
  have hopen := OpenMapping.is_open_map_of_not_is_meagre_range d hnon
  have hzero : (0 : B) ∈ d '' Metric.ball 0 (1 / 4 : ℝ) :=
    ⟨0, by norm_num, map_zero d⟩
  have hn := (hopen _ Metric.isOpen_ball).mem_nhds hzero
  rw [nhds_subtype_eq_comap] at hn
  obtain ⟨U, hU, hUd⟩ := Filter.mem_comap.mp hn
  rw [nhds_pi] at hU
  obtain ⟨S, t, ht, hSU⟩ := Filter.mem_pi'.mp hU
  choose r hr hrt using fun g => Metric.mem_nhds_iff.mp (ht g)
  have hsmall : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ S, ε ≤ r g := by
    clear hSU
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨ε, hε, hSε⟩ := ih
      refine ⟨min ε (r a), lt_min hε (hr a), ?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hSε g hg)
  obtain ⟨ε, hε, hεr⟩ := hsmall
  refine ⟨S, ε, hε, ?_⟩
  intro f hf
  have hdf : coboundary α f ∈ U := hSU fun g hg => hrt g (by
    simpa using (hf g hg).trans_le (hεr g hg))
  obtain ⟨z, hz, hze⟩ := hUd (show (d f : B) ∈ Subtype.val ⁻¹' U from hdf)
  have hze' : coboundary α z = coboundary α f := congrArg Subtype.val hze
  refine ⟨f - z, by rw [map_sub, hze', sub_self], ?_⟩
  simpa only [sub_sub_cancel, Metric.mem_ball, dist_zero_right] using hz

omit [T2Space X] in
private theorem norm_coboundary_le (α : G →* Homeomorph X X) (f : C(X, V)) (g : G) :
    ‖coboundary α f g‖ ≤ 2 * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖f (α g x) - f x‖ ≤ _
  calc
    ‖f (α g x) - f x‖ ≤ ‖f (α g x)‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ 2 * ‖f‖ := by linarith [f.norm_coe_le_norm (α g x), f.norm_coe_le_norm x]

/-- A finite set controlling distance to invariants generates a finite faithful
subaction, and its invariants are already invariants of the whole action. -/
private theorem finite_subgroup_of_control [Nontrivial V]
    (α : G →* Homeomorph X X) (hα : Injective α)
    (S : Finset G) (ε : ℝ) (hε : 0 < ε)
    (hcontrol : ∀ f : C(X, V), (∀ g ∈ S, ‖coboundary α f g‖ < ε) →
      ∃ v : C(X, V), coboundary α v = 0 ∧ ‖f - v‖ < (1 / 4 : ℝ)) :
    ∃ H : Subgroup G, Finite H ∧ (∀ s ∈ S, s ∈ H) ∧
      ∀ f : C(X, V), (∀ h : H, ∀ x, f (α h.val x) = f x) → coboundary α f = 0 := by
  classical
  let H := Subgroup.closure (S : Set G)
  letI : MulAction H X := {
    smul := fun h x => α h.val x
    one_smul := fun x => by change α 1 x = x; simp
    mul_smul := fun h k x => by
      change α (h.val * k.val) x = α h.val (α k.val x)
      rw [map_mul]; rfl }
  have hAfinite : ((Subtype.val : H → G) ⁻¹' (S : Set G)).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn S.finite_toSet
  let A : Finset H := hAfinite.toFinset
  let T : Finset H := A ∪ A⁻¹
  have hA : (A : Set H) = (Subtype.val : H → G) ⁻¹' (S : Set G) := by
    simp [A]
  have hT : Subgroup.closure (T : Set H) = ⊤ := by
    apply top_unique
    rw [← Subgroup.closure_closure_coe_preimage (k := (S : Set G)), ← hA]
    exact Subgroup.closure_mono (by intro a ha; exact Finset.mem_union_left _ ha)
  have hsym : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    simpa [T, Finset.mem_union, Finset.mem_inv, or_comm] using ht
  have hfaithful : Injective (MulAction.toPermHom H X) := by
    intro a b hab
    apply Subtype.ext
    apply hα
    apply Homeomorph.ext
    intro x
    have hx := congrArg (fun p : Equiv.Perm X => p x) hab
    exact hx
  have hfinite : Finite H := by
    by_contra hn
    letI : Infinite H := not_finite_iff_infinite.mp hn
    have hinf := Set.infinite_range_of_injective hfaithful
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨U, hdef, hdist⟩ := exists_banach_tent (V := V) T hsym hT
      (fun h => (α h.val).continuous) hinf (n + 1) (by omega)
    have hsmall : ∀ g ∈ S, ‖coboundary α U g‖ < ε := by
      intro g hg
      let h : H := ⟨g, Subgroup.subset_closure hg⟩
      have hh : h ∈ T := Finset.mem_union_left _ (by change h ∈ (A : Set H); rw [hA]; exact hg)
      exact (hdef h hh).trans_lt (by simpa only [Nat.cast_add, Nat.cast_one] using hn)
    obtain ⟨v, hv, hclose⟩ := hcontrol U hsmall
    have hinv : ∀ h : H, ∀ x, v (h • x) = v x := by
      intro h x
      have he := congrArg (fun c : G → C(X, V) => c h.val x) hv
      exact sub_eq_zero.mp he
    have hfar := hdist v hinv
    linarith
  refine ⟨H, hfinite, (fun s hs => Subgroup.subset_closure hs), ?_⟩
  intro f hf
  have hz : ∀ s ∈ S, coboundary α f s = 0 := by
    intro s hs
    ext x
    exact sub_eq_zero.mpr (hf ⟨s, Subgroup.subset_closure hs⟩ x)
  apply funext
  intro g
  by_contra hg
  have hnorm : ‖coboundary α f g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let a : ℝ := ‖coboundary α f g‖⁻¹
  obtain ⟨v, hv, hclose⟩ := hcontrol (a • f) (by
    intro s hs
    simpa [map_smul, hz s hs] using hε)
  have he : coboundary α (a • f - v) g = a • coboundary α f g := by
    rw [map_sub, hv, sub_zero, map_smul]
    rfl
  have hb := norm_coboundary_le α (a • f - v) g
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a)] at hb
  have ha : a * ‖coboundary α f g‖ = 1 := inv_mul_cancel₀ hnorm
  rw [ha] at hb
  linarith

/-- Equality of invariant spaces for a finite faithful subaction implies
pointwise orbit coverage. The selected element can vary with the point. -/
private theorem orbit_cover_of_invariants [Nontrivial V]
    (α : G →* Homeomorph X X) (H : Subgroup G) [Finite H]
    (hEq : ∀ f : C(X, V), (∀ h : H, ∀ x, f (α h.val x) = f x) →
      coboundary α f = 0) :
    ∀ g : G, ∀ x : X, ∃ h : H, α g x = α h.val x := by
  classical
  let K : Subgroup (Homeomorph X X) := H.map α
  letI : Finite K := Finite.of_surjective
    (fun h : H => (⟨α h.val, ⟨h.val, h.property, rfl⟩⟩ : K)) (by
      rintro ⟨k, h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩)
  letI : Fintype K := Fintype.ofFinite K
  have hcoverK : ∀ g : G, ∀ x : X, ∃ k : K, α g x = k.val x := by
    intro g x
    by_contra! hbad
    let y := α g x
    let O (z : X) : Set X := Set.range (fun k : K => k.val z)
    have hy : y ∉ O x := by
      rintro ⟨k, hk⟩
      exact hbad k hk.symm
    have hdis : Disjoint (O x) (O y) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨h, rfl⟩ ⟨k, hk⟩
      apply hy
      refine ⟨k⁻¹ * h, ?_⟩
      change k.val.symm (h.val x) = y
      change k.val y = h.val x at hk
      rw [← hk]
      exact k.val.symm_apply_apply y
    have hclosed (z : X) : IsClosed (O z) := (Set.finite_range _).isClosed
    obtain ⟨φ, hφx, hφy, _⟩ := exists_continuous_zero_one_of_isClosed
      (hclosed x) (hclosed y) hdis
    obtain ⟨e, he⟩ := exists_norm_eq V (c := 1) zero_le_one
    let f : C(X, V) := φ • ContinuousMap.const X e
    have hfx (k : K) : f (k.val.symm x) = 0 := by
      change φ ((k⁻¹ : K).val x) • e = 0
      simpa using congrArg (fun a : ℝ => a • e) (hφx ⟨k⁻¹, rfl⟩)
    have hfy (k : K) : f (k.val.symm y) = e := by
      change φ ((k⁻¹ : K).val y) • e = e
      simpa using congrArg (fun a : ℝ => a • e) (hφy ⟨k⁻¹, rfl⟩)
    have hAx : averaging K f x = 0 := by
      simp [averaging, ContinuousMap.compCLM_apply, hfx]
    have hAy : averaging K f y = e := by
      have hn : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [averaging, ContinuousMap.compCLM_apply, hfy, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]
    have hinv : ∀ h : H, ∀ z, averaging K f (α h.val z) = averaging K f z := by
      intro h z
      exact averaging_invariant K f ⟨α h.val, ⟨h.val, h.property, rfl⟩⟩ z
    have hz := congrArg (fun c : G → C(X, V) => c g x) (hEq (averaging K f) hinv)
    change averaging K f y - averaging K f x = 0 at hz
    rw [hAy, hAx, sub_zero] at hz
    have : ‖e‖ = 0 := by rw [hz, norm_zero]
    linarith
  intro g x
  obtain ⟨k, hk⟩ := hcoverK g x
  obtain ⟨h, hh, he⟩ := k.property
  exact ⟨⟨h, hh⟩, by simpa only [he] using hk⟩

/-- Closed range forces finite orbit coverage for a countable faithful action. -/
private theorem finite_orbit_cover_of_closed_range [Countable G] [CompleteSpace V]
    [Nontrivial V] (α : G →* Homeomorph X X) (hα : Injective α)
    (hc : IsClosed (Set.range (coboundary (V := V) α))) :
    ∃ H : Subgroup G, Finite H ∧ ∀ g : G, ∀ x : X, ∃ h : H, α g x = α h.val x := by
  obtain ⟨S, ε, hε, hcontrol⟩ := exists_finite_defect_control α hc
  obtain ⟨H, hH, _, hEq⟩ := finite_subgroup_of_control α hα S ε hε hcontrol
  letI : Finite H := hH
  exact ⟨H, hH, orbit_cover_of_invariants α H hEq⟩

/-- Closed Banach-valued coboundaries are classified by trivial coefficients or
finite-subgroup coverage of the actual point orbits.

proof_shape: content.
escape_witness: on the same finitely generated faithful action, the Banach tent
contradicts the finite-coordinate estimate unless the subgroup is finite;
scaling then identifies its invariant space with the full invariant space.
This is consumed by finite-orbit separation and the main necessity implication.
admission_basis: escape-witness. All private transport, averaging, coefficient
and estimate helpers are consumed on this classifier's live proof path.

The original group has no topology or countability hypothesis. The actual image
is countable, the cochain space carries the full product topology, and the
finite-subgroup witness may depend on both the group element and the point. -/
theorem closed_range_coboundary_iff [CompleteSpace V]
    (α : G →* Homeomorph X X) [Countable α.range] :
    IsClosed (Set.range (coboundary (V := V) α)) ↔
      Subsingleton V ∨ ∃ J : Subgroup α.range, Finite J ∧
        ∀ g : G, ∀ x : X, ∃ j : J, α g x = j.val.val x := by
  classical
  constructor
  · intro hc
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact Or.inl hV
    · letI : Nontrivial V := hV
      have hci := (isClosed_range_iff_actual_image α).mp hc
      obtain ⟨J, hJ, hcover⟩ := finite_orbit_cover_of_closed_range
        (V := V) α.range.subtype Subtype.val_injective hci
      exact Or.inr ⟨J, hJ, fun g x => hcover (α.rangeRestrict g) x⟩
  · rintro (hV | ⟨J, hJ, hcover⟩)
    · letI : Subsingleton V := hV
      exact (Set.toFinite (Set.range (coboundary (V := V) α))).isClosed
    · letI : Finite J := hJ
      exact isClosed_range_of_finite_orbit_cover α J hcover

#print axioms isClosed_range_iff_actual_image
#print axioms exists_banach_tent
#print axioms exists_finite_defect_control
#print axioms closed_range_coboundary_iff
#check @closed_range_coboundary_iff

end D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
