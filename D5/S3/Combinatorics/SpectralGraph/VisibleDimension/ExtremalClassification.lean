/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximal visible dimension forces Aut(K) = (A x F_2^r) : 2 or Dih(A) x F_2^s. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters

/-!
# The automorphism group of an extremal matrix

Let `K` be a real symmetric matrix on `2^r m` points, `m` odd, with a transitive automorphism group
and the maximal visible dimension `2^r (m + 1) / 2`.  Then `2^r` eigenvalues are simple and the
others are double, so automorphisms act on the eigenspaces as orthogonal maps of lines and planes.

The automorphisms with determinant one on every eigenspace form an abelian group `M` that contains
all squares.  An element of `M` with a fixed point is `1`, because a rotation of a plane that fixes
a nonzero vector is trivial and every vertex has a nonzero component in every eigenspace.  An
automorphism `g` commutes with `M` or inverts it.  Otherwise there are `u, u'` in `M` such that the
two nontrivial rotations `v = u⁻¹ (g u g⁻¹)` and `v' = u' (g u' g⁻¹)` have no common eigenspace on
which both act nontrivially; then `v v' + 1 = v + v'` as operators, which is impossible at a
coordinate vector.

All `2^r` sign characters occur, so the common kernel of the sign characters has orbits of odd
length `m`, every involution in it has a fixed point in every orbit, and `M` acts simply
transitively on every orbit.  The recognition theorem for the types A and B applies.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification

open SpectralDecomposition SignCharacters ExtremalActions

open private mem_spectrum_iff mem_spectrum_iff_mult sum_proj permOp_apply permOp_δ permOp_mem
  proj_permOp from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open private units_cast_inj stabilizer_le_signKernel exists_simple_signChar from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters

open private classify_group from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions

/-- The coordinate vector of a vertex. -/
local notation "δ" x:max => EuclideanSpace.single x (1 : ℝ)

section Plane

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem isometry_line (h : finrank ℝ W = 1) (A : Module.End ℝ W)
    (hA : ∀ v w, ⟪A v, A w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ LinearMap.det A = k ∧ ∀ v, A v = k • v := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ h
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
  have hgen := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).1 h
  obtain ⟨k, hk⟩ := hgen (A v₀)
  have hAv : ∀ v, A v = k • v := by
    intro v
    obtain ⟨c, rfl⟩ := hgen v
    rw [map_smul, ← hk, smul_comm]
  refine ⟨k, ?_, ?_, hAv⟩
  · have h1 := hA v₀ v₀
    rw [← hk, inner_smul_left, inner_smul_right] at h1
    have h2 : ⟪v₀, v₀⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hv₀
    have h3 : k * k = 1 := by
      apply mul_right_cancel₀ h2
      simpa [mul_assoc] using h1
    exact mul_self_eq_one_iff.1 h3
  · have h1 : A = k • LinearMap.id := LinearMap.ext fun v => by rw [hAv]; rfl
    rw [h1, LinearMap.det_smul, h, LinearMap.det_id]; simp

private theorem isometry_plane (b : OrthonormalBasis (Fin 2) ℝ W) (A : Module.End ℝ W)
    (hA : ∀ v w, ⟪A v, A w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∃ a c : ℝ, a ^ 2 + c ^ 2 = 1 ∧ A (b 0) = a • b 0 + c • b 1 ∧
      ((LinearMap.det A = 1 ∧ A (b 1) = (-c) • b 0 + a • b 1) ∨
       (LinearMap.det A = -1 ∧ A (b 1) = c • b 0 + (-a) • b 1)) := by
  set a := ⟪b 0, A (b 0)⟫_ℝ with ha
  set c := ⟪b 1, A (b 0)⟫_ℝ with hc
  set p := ⟪b 0, A (b 1)⟫_ℝ with hp
  set d := ⟪b 1, A (b 1)⟫_ℝ with hd
  have h0 : A (b 0) = a • b 0 + c • b 1 := by
    have := b.sum_repr (A (b 0))
    rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply] at this
    exact this.symm
  have h1 : A (b 1) = p • b 0 + d • b 1 := by
    have := b.sum_repr (A (b 1))
    rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply] at this
    exact this.symm
  have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := fun i j =>
    orthonormal_iff_ite.1 b.orthonormal i j
  have e1 : a ^ 2 + c ^ 2 = 1 := by
    have := hA (b 0) (b 0)
    rw [h0] at this
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb] at this
    simp at this; linarith
  have e2 : p ^ 2 + d ^ 2 = 1 := by
    have := hA (b 1) (b 1)
    rw [h1] at this
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb] at this
    simp at this; linarith
  have e3 : a * p + c * d = 0 := by
    have := hA (b 0) (b 1)
    rw [h0, h1] at this
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb] at this
    simp at this; linarith
  have hdet : LinearMap.det A = a * d - p * c := by
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
    rfl
  have e4 : (a * d - p * c) ^ 2 = 1 := by nlinarith
  refine ⟨a, c, e1, h0, ?_⟩
  rcases sq_eq_one_iff.1 e4 with h | h
  · left
    have f1 : d = a := by
      linear_combination (-d) * e1 + a * h + c * e3
    have f2 : p = -c := by
      linear_combination (-p) * e1 + a * e3 - c * h
    exact ⟨hdet.trans h, by rw [h1, f1, f2]⟩
  · right
    have f1 : d = -a := by
      linear_combination (-d) * e1 + a * h + c * e3
    have f2 : p = c := by
      linear_combination (-p) * e1 + a * e3 - c * h
    exact ⟨hdet.trans h, by rw [h1, f1, f2]⟩

/-- Orthogonal maps `A`, `B` of a line or a plane: the determinant is `±1`; maps of determinant one
commute; a map of determinant `-1` is an involution; a map of determinant one fixing a nonzero
vector is the identity. -/
private theorem small_isometry (h : finrank ℝ W = 1 ∨ finrank ℝ W = 2) (A : Module.End ℝ W)
    (hA : ∀ v w, ⟪A v, A w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (LinearMap.det A = 1 ∨ LinearMap.det A = -1) ∧
    (∀ B : Module.End ℝ W, (∀ v w, ⟪B v, B w⟫_ℝ = ⟪v, w⟫_ℝ) → LinearMap.det A = 1 →
      LinearMap.det B = 1 → A * B = B * A) ∧
    (LinearMap.det A = -1 → A * A = 1) ∧
    (LinearMap.det A = 1 → ∀ v, v ≠ 0 → A v = v → A = 1) := by
  rcases h with h | h
  · obtain ⟨k, hk, hdet, hAv⟩ := isometry_line h A hA
    refine ⟨hdet ▸ hk, fun B hB _ _ => ?_, fun _ => ?_, fun h1 _ _ _ => ?_⟩
    · obtain ⟨l, -, -, hBv⟩ := isometry_line h B hB
      ext v; simp only [Module.End.mul_apply, hAv, hBv, smul_comm k l]
    · ext v
      rw [Module.End.mul_apply, hAv, hAv, smul_smul]
      rcases hk with rfl | rfl <;> simp
    · ext v; rw [hAv, ← hdet, h1, one_smul]; rfl
  · have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ h
    let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr h)
    obtain ⟨a, c, e, h0, h1⟩ := isometry_plane b A hA
    refine ⟨h1.imp (·.1) (·.1), fun B hB hAd hBd => ?_, fun hAd => ?_, fun hAd v hv hAv => ?_⟩
    · obtain ⟨a', c', e', h0', h1'⟩ := isometry_plane b B hB
      have h1 := (h1.resolve_right fun h => by rw [hAd] at h; norm_num at h).2
      have h1' := (h1'.resolve_right fun h => by rw [hBd] at h; norm_num at h).2
      refine b.toBasis.ext fun i => ?_
      rw [b.coe_toBasis]
      fin_cases i
      · simp only [Module.End.mul_apply, Fin.zero_eta, h0, h0', h1, h1', map_add, map_smul]
        module
      · simp only [Module.End.mul_apply, Fin.mk_one, h0, h0', h1, h1', map_add, map_smul]
        module
    · have h1 := (h1.resolve_left fun h => by rw [hAd] at h; norm_num at h).2
      refine b.toBasis.ext fun i => ?_
      rw [b.coe_toBasis]
      have e' : a * a + c * c = 1 := by linarith
      fin_cases i
      · simp only [Module.End.mul_apply, Fin.zero_eta, h0, h1, map_add, map_smul,
          Module.End.one_apply]
        calc _ = (a * a + c * c) • b 0 := by module
          _ = b 0 := by rw [e', one_smul]
      · simp only [Module.End.mul_apply, Fin.mk_one, h0, h1, map_add, map_smul,
          Module.End.one_apply]
        calc _ = (a * a + c * c) • b 1 := by module
          _ = b 1 := by rw [e', one_smul]
    · have h1 := (h1.resolve_right fun h => by rw [hAd] at h; norm_num at h).2
      set x := ⟪b 0, v⟫_ℝ with hx
      set y := ⟪b 1, v⟫_ℝ with hy
      have hvb : v = x • b 0 + y • b 1 := by
        have := b.sum_repr v
        rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply] at this
        exact this.symm
      have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := fun i j =>
        orthonormal_iff_ite.1 b.orthonormal i j
      have e1 : x = a * x - c * y := by
        have : ⟪b 0, A v⟫_ℝ = a * x - c * y := by
          conv_lhs => rw [hvb, map_add, map_smul, map_smul, h0, h1]
          simp only [inner_add_right, inner_smul_right, hb]; simp; ring
        rw [← this, hAv]
      have e2 : y = c * x + a * y := by
        have : ⟪b 1, A v⟫_ℝ = c * x + a * y := by
          conv_lhs => rw [hvb, map_add, map_smul, map_smul, h0, h1]
          simp only [inner_add_right, inner_smul_right, hb]; simp; ring
        rw [← this, hAv]
      have e3 : 0 < x ^ 2 + y ^ 2 := by
        by_contra hcon
        have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        apply hv; rw [hvb, hx0, hy0]; simp
      have ea : a = 1 := by
        have : a * (x ^ 2 + y ^ 2) = 1 * (x ^ 2 + y ^ 2) := by
          linear_combination (-x) * e1 - y * e2
        exact mul_right_cancel₀ e3.ne' this
      have ec : c = 0 := by rw [ea] at e; nlinarith
      refine b.toBasis.ext fun i => ?_
      rw [b.coe_toBasis]
      fin_cases i
      · simp only [Fin.zero_eta, h0, ea, ec, Module.End.one_apply]; simp
      · simp only [Fin.mk_one, h1, ea, ec, Module.End.one_apply]; simp

end Plane

variable {X : Type u} [Fintype X] [DecidableEq X]

section Rotation

/-- The action of `Aut(K)` on an eigenspace. -/
private noncomputable def actOn (K : Matrix X X ℝ) (μ : ℝ) :
    autGroup K →* Module.End ℝ (eigSpace K μ) where
  toFun σ := (permOp σ.1).toLinearEquiv.toLinearMap.restrict fun _ hv => permOp_mem σ.2 hv
  map_one' := by ext v; rfl
  map_mul' σ τ := by ext v; rfl

private theorem coe_actOn (K : Matrix X X ℝ) (μ : ℝ) (σ : autGroup K) (v : eigSpace K μ) :
    (actOn K μ σ v : EuclideanSpace ℝ X) = permOp σ.1 v := rfl

private theorem actOn_inner (K : Matrix X X ℝ) (μ : ℝ) (σ : autGroup K) (v w : eigSpace K μ) :
    ⟪actOn K μ σ v, actOn K μ σ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [Submodule.coe_inner, coe_actOn, coe_actOn, LinearIsometryEquiv.inner_map_map]; rfl

/-- The automorphisms acting with determinant one on every eigenspace. -/
private noncomputable def rotGroup (K : Matrix X X ℝ) : Subgroup (autGroup K) :=
  ⨅ μ : ℝ, (LinearMap.det.comp (actOn K μ)).ker

private theorem mem_rotGroup {K : Matrix X X ℝ} {σ : autGroup K} :
    σ ∈ rotGroup K ↔ ∀ μ, LinearMap.det (actOn K μ σ) = 1 := by
  simp [rotGroup, Subgroup.mem_iInf, MonoidHom.mem_ker]

private theorem mem_rotGroup' {K : Matrix X X ℝ} {σ : autGroup K} :
    σ ∈ rotGroup K ↔ ∀ μ ∈ spectrum ℝ K, LinearMap.det (actOn K μ σ) = 1 := by
  rw [mem_rotGroup]
  refine ⟨fun h μ _ => h μ, fun h μ => ?_⟩
  by_cases hμ : μ ∈ spectrum ℝ K
  · exact h μ hμ
  · rw [mem_spectrum_iff, not_not] at hμ
    have : Subsingleton (eigSpace K μ) := by rw [hμ]; infer_instance
    exact LinearMap.det_eq_one_of_subsingleton _

omit [DecidableEq X] in
private theorem perm_eq_of_permOp {σ τ : Equiv.Perm X} (h : ∀ v, permOp σ v = permOp τ v)
    : σ = τ := by
  classical
  ext x
  have h1 := h (δ x)
  rw [permOp_δ, permOp_δ] at h1
  have h2 := congrArg (fun f : EuclideanSpace ℝ X => f (σ x)) h1
  simp only [PiLp.single_apply] at h2
  by_contra hne
  rw [ite_eq_right hne] at h2
  simp at h2

private theorem eq_of_actOn {K : Matrix X X ℝ} (hK : K.IsSymm) {σ τ : autGroup K}
    (h : ∀ μ ∈ spectrum ℝ K, actOn K μ σ = actOn K μ τ) : σ = τ := by
  refine Subtype.ext (perm_eq_of_permOp fun v => ?_)
  rw [← sum_proj hK v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  exact congrArg Subtype.val (LinearMap.congr_fun (h μ (by simpa using hμ))
    ⟨_, Submodule.starProjection_apply_mem _ _⟩)

variable {K : Matrix X X ℝ} (hK : K.IsSymm) [MulAction.IsPretransitive (autGroup K) X]
  (h12 : ∀ μ ∈ spectrum ℝ K, mult K μ = 1 ∨ mult K μ = 2)

include hK h12

omit [MulAction.IsPretransitive (autGroup K) X] in
private theorem rot_comm : ∀ u ∈ rotGroup K, ∀ v ∈ rotGroup K, u * v = v * u := by
  intro u hu v hv
  refine eq_of_actOn hK fun μ hμ => ?_
  rw [map_mul, map_mul]
  exact (small_isometry (h12 μ hμ) _ (actOn_inner K μ u)).2.1 _ (actOn_inner K μ v)
    (mem_rotGroup.1 hu μ) (mem_rotGroup.1 hv μ)

omit hK [MulAction.IsPretransitive (autGroup K) X] in
private theorem sq_mem_rot (g : autGroup K) : g ^ 2 ∈ rotGroup K := by
  rw [mem_rotGroup']
  intro μ hμ
  rw [map_pow, map_pow]
  rcases (small_isometry (h12 μ hμ) _ (actOn_inner K μ g)).1 with h | h <;> rw [h] <;> norm_num

private theorem rot_semiregular : ∀ u ∈ rotGroup K, ∀ x : X, u • x = x → u = 1 := by
  intro u hu x hx
  refine eq_of_actOn hK fun μ hμ => ?_
  rw [map_one]
  have hG : ∀ (g : autGroup K) (x y : X), K (g • x) (g • y) = K x y := fun g x y => g.2 x y
  have hv : (eigSpace K μ).starProjection (δ x) ≠ 0 := by
    intro h0
    have h1 := norm_sq_proj hG μ x
    rw [h0, norm_zero] at h1
    have h2 : (0 : ℝ) < mult K μ := by exact_mod_cast mem_spectrum_iff_mult.1 hμ
    have : Nonempty X := ⟨x⟩
    have h3 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have := div_pos h2 h3
    norm_num at h1
    linarith
  refine (small_isometry (h12 μ hμ) _ (actOn_inner K μ u)).2.2.2 (mem_rotGroup.1 hu μ)
    ⟨_, Submodule.starProjection_apply_mem _ (δ x)⟩ (fun h => hv (congrArg Subtype.val h)) ?_
  apply Subtype.ext
  have hx' : (u : Equiv.Perm X) x = x := hx
  rw [coe_actOn, ← proj_permOp u.2, permOp_δ, hx']

/-- If on every eigenspace one of two rotations is trivial, one of them is trivial. -/
private theorem rot_eq_one_or [Nonempty X] {v v' : autGroup K} (hv : v ∈ rotGroup K)
    (hv' : v' ∈ rotGroup K)
    (h : ∀ μ ∈ spectrum ℝ K, actOn K μ v = 1 ∨ actOn K μ v' = 1) : v = 1 ∨ v' = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : ∀ f : EuclideanSpace ℝ X,
      permOp v.1 (permOp v'.1 f) + f = permOp v.1 f + permOp v'.1 f := by
    intro f
    rw [← sum_proj hK f]
    simp only [map_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hm : (eigSpace K μ).starProjection f ∈ eigSpace K μ :=
      Submodule.starProjection_apply_mem _ _
    rcases h μ (by simpa using hμ) with h2 | h2
    · have h3 : ∀ w ∈ eigSpace K μ, permOp v.1 w = w := fun w hw =>
        congrArg Subtype.val (LinearMap.congr_fun h2 ⟨w, hw⟩)
      rw [h3 _ (permOp_mem v'.2 hm), h3 _ hm, add_comm]
    · have h3 : ∀ w ∈ eigSpace K μ, permOp v'.1 w = w := fun w hw =>
        congrArg Subtype.val (LinearMap.congr_fun h2 ⟨w, hw⟩)
      rw [h3 _ hm]
  by_contra hcon
  push Not at hcon
  have h2 := congrArg (fun f : EuclideanSpace ℝ X => f x) (h1 (δ x))
  simp only [permOp_δ, PiLp.add_apply, PiLp.single_apply] at h2
  have h3 : ¬ x = v.1 x := fun h => hcon.1 (rot_semiregular hK h12 v hv x h.symm)
  have h4 : ¬ x = v'.1 x := fun h => hcon.2 (rot_semiregular hK h12 v' hv' x h.symm)
  rw [ite_eq_right h3, ite_eq_right h4] at h2
  split_ifs at h2 <;> norm_num at h2

private theorem rot_dichotomy [Nonempty X] (g : autGroup K) :
    (∀ u ∈ rotGroup K, g * u = u * g) ∨ (∀ u ∈ rotGroup K, g * u = u⁻¹ * g) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, hne⟩, ⟨u', hu', hne'⟩⟩ := hcon
  have hconj : ∀ w ∈ rotGroup K, g * w * g⁻¹ ∈ rotGroup K := by
    intro w hw
    rw [mem_rotGroup]
    intro μ
    have h1 : LinearMap.det (actOn K μ (g * w * g⁻¹))
        = LinearMap.det (actOn K μ g) * LinearMap.det (actOn K μ w)
          * LinearMap.det (actOn K μ g⁻¹) := by
      rw [map_mul, map_mul, map_mul, map_mul]
    rw [h1, mem_rotGroup.1 hw μ, mul_one, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have key := rot_eq_one_or hK h12 (v := u⁻¹ * (g * u * g⁻¹)) (v' := u' * (g * u' * g⁻¹))
    ((rotGroup K).mul_mem ((rotGroup K).inv_mem hu) (hconj u hu))
    ((rotGroup K).mul_mem hu' (hconj u' hu')) (by
      intro μ hμ
      have hs := fun w : autGroup K => small_isometry (h12 μ hμ) _ (actOn_inner K μ w)
      have hgg : actOn K μ g * actOn K μ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rcases (hs g).1 with hd | hd
      · left
        have h1 := (hs g).2.1 _ (actOn_inner K μ u) hd (mem_rotGroup.1 hu μ)
        rw [map_mul, map_mul, map_mul, h1, mul_assoc, hgg, mul_one, ← map_mul, inv_mul_cancel,
          map_one]
      · right
        have h1 := (hs g).2.2.1 hd
        have h2 := (hs (g * u')).2.2.1 (by rw [map_mul, map_mul, hd, mem_rotGroup.1 hu' μ, mul_one])
        have h3 : actOn K μ g⁻¹ = actOn K μ g := by
          calc actOn K μ g⁻¹ = (actOn K μ g * actOn K μ g) * actOn K μ g⁻¹ := by rw [h1, one_mul]
            _ = actOn K μ g := by rw [mul_assoc, hgg, mul_one]
        rw [map_mul] at h2
        rw [map_mul, map_mul, map_mul, h3]
        calc actOn K μ u' * (actOn K μ g * actOn K μ u' * actOn K μ g)
            = (actOn K μ g * actOn K μ g) * (actOn K μ u' * (actOn K μ g * actOn K μ u'
                * actOn K μ g)) := by rw [h1, one_mul]
          _ = actOn K μ g * ((actOn K μ g * actOn K μ u') * (actOn K μ g * actOn K μ u'))
                * actOn K μ g := by simp only [mul_assoc]
          _ = 1 := by rw [h2, mul_one, h1])
  rcases key with h | h
  · apply hne
    have : g * u * g⁻¹ = u := (inv_mul_eq_one.1 h).symm
    exact mul_inv_eq_iff_eq_mul.1 this
  · apply hne'
    have : g * u' * g⁻¹ = u'⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    exact mul_inv_eq_iff_eq_mul.1 this

end Rotation

section Equality

private theorem exists_fixed_of_odd {α : Type*} [Finite α] (hα : Odd (Nat.card α)) (f : α → α)
    (hf : ∀ a, f (f a) = a) : ∃ a, f a = a := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let σ : Equiv.Perm α := ⟨f, f, hf, hf⟩
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (σ := σ) ?_ ?_
  · rw [← Nat.card_eq_fintype_card, ← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hα
  · ext a; simp [pow_two, σ, hf]

omit [Fintype X] [DecidableEq X] in
private theorem autGroup_smul (K : Matrix X X ℝ) (σ : autGroup K) (x : X) : σ • x = σ.1 x := rfl

private theorem typeAB_of_extremal {K : Matrix X X ℝ} (hK : K.IsSymm)
    [MulAction.IsPretransitive (autGroup K) X] {r m : ℕ} (hm : Odd m)
    (hN : Fintype.card X = 2 ^ r * m) (hs : (simpleEigenvalues K).ncard = 2 ^ r)
    (h12 : ∀ μ ∈ spectrum ℝ K, mult K μ = 1 ∨ mult K μ = 2) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
      (PermIso (autGroup K) (typeA A r) ∨ ∃ s, r = s + 1 ∧ PermIso (autGroup K) (typeB A s)) := by
  classical
  have hG : ∀ (g : autGroup K) (x y : X), K (g • x) (g • y) = K x y := fun g x y => g.2 x y
  have hne : Nonempty X := Fintype.card_pos_iff.1
      (by rw [hN]; exact Nat.mul_pos (by positivity) hm.pos)
  obtain ⟨x₀⟩ := hne
  have hne : Nonempty X := ⟨x₀⟩
  set S := signKernel (autGroup K) X with hSdef
  -- all sign characters are realised
  obtain ⟨k, hkr, hkc, -, hk1, -, -⟩ := visibleDim_bound hK hG hm hN x₀
  have hkr' : 2 ^ k = 2 ^ r :=
    le_antisymm (Nat.pow_le_pow_right (by norm_num) hkr) (hs ▸ hk1)
  obtain ⟨χ, hχ, hχf⟩ := exists_simple_signChar hG
  have hχs : Function.Surjective χ := by
    have hf : Finite (simpleEigenvalues K) := Finite.of_injective χ hχ
    exact ((Nat.bijective_iff_injective_and_card χ).2 ⟨hχ, by
      rw [Nat.card_coe_set_eq, hs, hkc, hkr']⟩).2
  have hrotS : rotGroup K ≤ S := by
    intro g hg ψ hψ
    obtain ⟨μ, hμ⟩ := hχs ⟨ψ, hψ⟩
    obtain ⟨f, hf, hf0, hfg⟩ := hχf μ
    have hfr : finrank ℝ (eigSpace K μ) = 1 := μ.2
    obtain ⟨c, -, hdet, hc⟩ := isometry_line hfr _ (actOn_inner K μ g⁻¹)
    rw [mem_rotGroup.1 ((rotGroup K).inv_mem hg) μ] at hdet
    have h1 : permOp g⁻¹.1 f = f := by
      have := congrArg Subtype.val (hc ⟨f, hf⟩)
      rw [← hdet, one_smul] at this
      exact this
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf0 (by ext x; exact hcon x)
    have h2 : f (g • x) = f x := by
      have := congrArg (fun f : EuclideanSpace ℝ X => f x) h1
      simp only [permOp_apply] at this
      rw [← this]; simp [autGroup_smul]
    rw [hfg, hμ] at h2
    have h3 : (((ψ g : ℤˣ) : ℤ) : ℝ) = ((1 : ℤˣ) : ℤ) := by
      apply mul_right_cancel₀ hx
      simpa using h2
    exact units_cast_inj h3
  -- orbits of `S` have `m` elements
  have hSi : S.index = 2 ^ r := by rw [← (card_signChars (autGroup K) X).1, hkc, hkr']
  have hSo : ∀ x : X, Nat.card (MulAction.orbit S x) = m := by
    intro x
    have h1 := Subgroup.relIndex_mul_index (stabilizer_le_signKernel (autGroup K) X x)
    rw [← hSdef, hSi, MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, hN,
      mul_comm (2 ^ r)] at h1
    have h2 := Nat.eq_of_mul_eq_mul_right (by positivity) h1
    rw [← h2, Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    rfl
  have hfix : ∀ g ∈ S, g ^ 2 = 1 → ∀ x : X, ∃ y ∈ MulAction.orbit S x, g • y = y := by
    intro g hg hg2 x
    obtain ⟨y, hy⟩ := exists_fixed_of_odd (α := MulAction.orbit S x) (by rw [hSo]; exact hm)
      (fun y => ⟨g • y.1, (MulAction.mem_orbit_smul (⟨g, hg⟩ : S) y.1 |> fun _ => by
        obtain ⟨s, hs⟩ := y.2
        exact ⟨⟨g, hg⟩ * s, by rw [← hs]; exact mul_smul (⟨g, hg⟩ : S) s x⟩)⟩)
      (fun y => Subtype.ext (by change g • g • y.1 = y.1; rw [smul_smul, ← pow_two, hg2, one_smul]))
    exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
  have hsemi := rot_semiregular hK h12
  have hfinΓ : Finite (autGroup K) := inferInstance
  have hrotodd : ∀ u ∈ rotGroup K, u ^ 2 = 1 → u = 1 := by
    intro u hu hu2
    obtain ⟨y, -, hy⟩ := hfix u (hrotS hu) hu2 x₀
    exact hsemi u hu y hy
  have hnormal : (rotGroup K).Normal := by
    unfold rotGroup
    exact Subgroup.normal_iInf_normal fun μ => inferInstance
  have hsq := sq_mem_rot h12
  -- `rotGroup K` acts simply transitively on every orbit of `S`
  let φ : ∀ x : X, rotGroup K → MulAction.orbit S x := fun x u =>
    ⟨u.1 • x, ⟨⟨u.1, hrotS u.2⟩, rfl⟩⟩
  have hφ : ∀ x, Function.Injective (φ x) := by
    intro x u v h
    have h1 : u.1 • x = v.1 • x := congrArg Subtype.val h
    have h2 := hsemi (v.1⁻¹ * u.1) ((rotGroup K).mul_mem ((rotGroup K).inv_mem v.2) u.2) x
      (by rw [mul_smul, h1, inv_smul_smul])
    exact Subtype.ext (inv_mul_eq_one.1 h2).symm
  have hMcard : Nat.card (rotGroup K) = m := by
    apply le_antisymm
    · rw [← hSo x₀]; exact Nat.card_le_card_of_injective _ (hφ x₀)
    · refine Nat.le_of_dvd Nat.card_pos ?_
      have hp : IsPGroup 2 (autGroup K ⧸ rotGroup K) := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H g =>
          exact ⟨1, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; simpa using hsq g⟩
      obtain ⟨j, hj⟩ := (IsPGroup.iff_card (p := 2)).1 hp
      have h1 : m ∣ Nat.card (autGroup K) := by
        refine (Dvd.intro_left (2 ^ r) hN.symm).trans ?_
        rw [← Nat.card_eq_fintype_card, ← MulAction.index_stabilizer_of_transitive (autGroup K) x₀]
        exact Subgroup.index_dvd_card _
      have h2 : Nat.card (rotGroup K) * 2 ^ j = Nat.card (autGroup K) := by
        rw [← hj]; exact (rotGroup K).card_mul_index
      rw [← h2] at h1
      exact (Nat.Coprime.pow_right j (Nat.coprime_two_right.2 hm)).dvd_of_dvd_mul_right h1
  have hφs : ∀ x, Function.Surjective (φ x) := fun x =>
    ((Nat.bijective_iff_injective_and_card (φ x)).2 ⟨hφ x, by rw [hSo, hMcard]⟩).2
  refine classify_group x₀ (rotGroup K) hm hMcard hN (rot_comm hK h12) hsq
    (rot_dichotomy hK h12) ?_ ?_ (autGroup K) (fun σ => ⟨fun h => ⟨⟨σ, h⟩, fun _ => rfl⟩, ?_⟩)
  · -- the centraliser is semiregular
    intro c hc x hx
    have hcS : c ∈ S := stabilizer_le_signKernel (autGroup K) X x hx
    have hc2 : c ^ 2 = 1 := hsemi _ (hsq c) x (by rw [pow_two, mul_smul, hx, hx])
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨z, hz, hcz⟩ := hfix c hcS hc2 y
    obtain ⟨u, hu⟩ := hφs y ⟨z, hz⟩
    have hu : u.1 • y = z := congrArg Subtype.val hu
    rw [one_smul]
    apply (MulAction.injective u.1)
    change u.1 • c • y = u.1 • y
    rw [smul_smul, ← hc _ u.2, mul_smul, hu, hcz]
  · -- inversion of a transitive abelian subgroup
    intro C hCc hCt
    choose ρ hρC hρ using hCt
    have hwd : ∀ c ∈ C, ∀ d ∈ C, c • x₀ = d • x₀ → c⁻¹ • x₀ = d⁻¹ • x₀ := by
      intro c hc d hd h
      have h1 : c⁻¹ * d⁻¹ = d⁻¹ * c⁻¹ := hCc _ (C.inv_mem hc) _ (C.inv_mem hd)
      calc c⁻¹ • x₀ = (c⁻¹ * d⁻¹) • d • x₀ := by rw [mul_smul, inv_smul_smul]
        _ = (d⁻¹ * c⁻¹) • c • x₀ := by rw [h1, h]
        _ = d⁻¹ • x₀ := by rw [mul_smul, inv_smul_smul]
    let f : X → X := fun x => (ρ x)⁻¹ • x₀
    have hf : ∀ c ∈ C, f (c • x₀) = c⁻¹ • x₀ := fun c hc =>
      hwd _ (hρC _) c hc (hρ _)
    have hff : ∀ x, f (f x) = x := by
      intro x
      change f ((ρ x)⁻¹ • x₀) = x
      rw [hf _ (C.inv_mem (hρC x)), inv_inv, hρ]
    have hfK : ∀ x y, K (f x) (f y) = K x y := by
      intro x y
      have h1 : (ρ x * ρ y) • f x = y := by
        rw [hCc _ (hρC x) _ (hρC y), mul_smul]; change ρ y • ρ x • (ρ x)⁻¹ • x₀ = y
        rw [smul_inv_smul, hρ]
      have h2 : (ρ x * ρ y) • f y = x := by
        rw [mul_smul]; change ρ x • ρ y • (ρ y)⁻¹ • x₀ = x
        rw [smul_inv_smul, hρ]
      rw [← hG (ρ x * ρ y), h1, h2]
      exact hK.apply x y
    exact ⟨⟨⟨f, f, hff, hff⟩, hfK⟩, fun c hc => hf c hc⟩
  · rintro ⟨g, hg⟩
    have : σ = g.1 := Equiv.ext hg
    rw [this]; exact g.2

/-- **Classification of the extremal matrices.**  Let `K` be a real symmetric matrix whose
automorphism group is transitive on the `|X| = 2^r m` points, `m` odd, and let the visible dimension
have its maximal value `2^(r-1) (m+1)`.  Then for some abelian group `A` of order `m`, `Aut(K)` is
permutation-isomorphic to `(A × (ℤ/2)^r) ⋊ ⟨(u,e) ↦ (-u,e)⟩` acting on `A × (ℤ/2)^r`, or `r ≥ 1` and
it is permutation-isomorphic to `Dih(A) × (ℤ/2)^(r-1)` acting regularly on itself. -/
theorem extremal_classification {K : Matrix X X ℝ} (hK : K.IsSymm)
    [MulAction.IsPretransitive (autGroup K) X] {r m : ℕ} (hm : Odd m)
    (hN : Fintype.card X = 2 ^ r * m) {x : X} (hx : 2 * visibleDim K x = 2 ^ r * (m + 1)) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
      (PermIso (autGroup K) (typeA A r) ∨ ∃ s, r = s + 1 ∧ PermIso (autGroup K) (typeB A s)) := by
  obtain ⟨h1, h2⟩ := (visibleDim_eq_max_iff hK
    (fun (g : autGroup K) (x y : X) => g.2 x y) hm hN x).1 hx
  exact typeAB_of_extremal hK hm hN h1 h2

end Equality

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
