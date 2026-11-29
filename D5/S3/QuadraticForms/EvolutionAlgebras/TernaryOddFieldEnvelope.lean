/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five-dimensional evolution envelopes for ternary products over fields with two nonzero and at least four elements. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import OmegaBuild.Commands

/-!
# Five-dimensional evolution envelopes for ternary products

This proves the dimension-three upper bound in Question 3.7 of
https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7 for fields of characteristic
different from two with at least four elements.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

namespace D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev Form (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] K

private def Symmetric (Q : Form K V) : Prop := ∀ x y, Q x y = Q y x

private theorem form_eq_of_diagonal (two : (2 : K) ≠ 0) (Q R : Form K V)
    (hQ : Symmetric Q) (hR : Symmetric R) (h : ∀ v, Q v v = R v v) : Q = R := by
  apply LinearMap.ext₂
  intro x y
  have hxy := h (x + y)
  simp only [map_add, LinearMap.add_apply] at hxy
  rw [hQ y x, hR y x] at hxy
  apply mul_left_cancel₀ two
  linear_combination hxy - h x - h y

/-- Two nonproportional symmetric forms have a point with independent polars. -/
private theorem exists_polar_determinant (two : (2 : K) ≠ 0)
    (A B : Form K V) (hA : Symmetric A) (hB : Symmetric B)
    (hne : A ≠ 0) (hBline : ∀ c : K, B ≠ c • A) :
    ∃ x y z, A x y * B x z ≠ B x y * A x z := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ : ∃ e, A e e ≠ 0 := by
    by_contra! hz
    exact hne (form_eq_of_diagonal two A 0 hA (fun _ _ => rfl) (by simpa using hz))
  let c := B e e / A e e
  have heb (z : V) : B e z = c * A e z := by
    have hd := h e e z
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff he).2
    linear_combination hd
  have hx (x : V) (hx : A x e ≠ 0) (z : V) : B x z = c * A x z := by
    have hd := h x e z
    rw [hB x e, heb x, ← hA x e] at hd
    apply mul_left_cancel₀ hx
    linear_combination hd
  apply hBline c
  apply LinearMap.ext₂
  intro x z
  change B x z = c * A x z
  by_cases hn : A x e = 0
  · have hxe : A (x + e) e ≠ 0 := by simpa [map_add, hn] using he
    have hh := hx (x + e) hxe z
    simp only [map_add, LinearMap.add_apply] at hh
    linear_combination hh - heb z
  · exact hx x hn z

/-- A smooth isotropic vector extends to a hyperbolic pair. -/
private theorem hyperbolic_partner (two : (2 : K) ≠ 0) (Q : Form K V)
    (hQ : Symmetric Q) {e g : V} (he : Q e e = 0) (hg : Q e g ≠ 0) :
    ∃ f, Q f f = 0 ∧ Q e f = 1 := by
  let u := (Q e g)⁻¹ • g
  have hu : Q e u = 1 := by simp [u, hg]
  have hue : Q u e = 1 := (hQ u e).trans hu
  refine ⟨u - (Q u u / 2) • e, ?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      he, hu, hue]
    field_simp [two]
    ring
  · simp [map_sub, map_smul, he, hu]

private theorem hyperbolic_complement (Q : Form K V) (hQ : Symmetric Q)
    {e f : V} (he : Q e e = 0) (hf : Q f f = 0) (hef : Q e f = 1) (x : V) :
    ∃ (s t : K) (z : V), Q e z = 0 ∧ Q f z = 0 ∧ x = s • e + t • f + z := by
  have hfe : Q f e = 1 := (hQ f e).trans hef
  refine ⟨Q f x, Q e x, x - (Q f x • e + Q e x • f), ?_, ?_, ?_⟩
  · simp [map_sub, map_add, map_smul, he, hef]
  · simp [map_sub, map_add, map_smul, hf, hfe]
  · exact (add_sub_cancel _ _).symm

private theorem form_on_split (Q : Form K V) (hQ : Symmetric Q)
    (e f z : V) (he : Q e e = 0) (hf : Q f f = 0) (s t : K) :
    Q (s • e + t • f + z) (s • e + t • f + z) =
      2 * s * t * Q e f + 2 * s * Q e z + 2 * t * Q f z + Q z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hQ f e, hQ z e, hQ z f, he, hf]
  ring

private theorem field_width (h : (4 : Cardinal) ≤ Cardinal.mk K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  classical
  by_contra! hn
  let f : Fin 3 → K := ![0, 1, -1]
  have hsurj : Function.Surjective f := by
    intro x
    by_cases h0 : x = 0
    · exact ⟨0, h0.symm⟩
    by_cases h1 : x = 1
    · exact ⟨1, h1.symm⟩
    exact ⟨2, (hn x h0 h1).symm⟩
  have hc : Cardinal.mk K ≤ 3 := by
    simpa using Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
  have h43 := h.trans hc
  norm_num at h43

private theorem quadratic_three_points (two : (2 : K) ≠ 0)
    {u : K} (h₁ : u ≠ 1) (h₂ : u ≠ -1)
    {a b c : K} (h : ∀ s : K, s ≠ 0 → a*s^2 + b*s + c = 0)
    (hu : u ≠ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp := h 1 one_ne_zero
  have hm := h (-1) (neg_ne_zero.mpr one_ne_zero)
  have hb : b = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * b = 0 by linear_combination hp - hm)).resolve_left two
  have hn : u^2 - 1 ≠ 0 := by
    rw [show u^2 - 1 = (u - 1) * (u - (-1)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * (u^2 - 1) = 0 by
      linear_combination h u hu - hp - (u - 1)*hb)).resolve_right hn
  exact ⟨ha, hb, by simpa [ha, hb] using hp⟩

private theorem isotropic_test (two : (2 : K) ≠ 0)
    (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (Q R : Form K V) (hQ : Symmetric Q) (hR : Symmetric R)
    {e f z : V} (he : Q e e = 0) (hf : Q f f = 0) (hef : Q e f = 1)
    (hez : Q e z = 0) (hfz : Q f z = 0)
    (hr : ∀ v, Q v v = 0 → R v v = 0) :
    R e z = 0 ∧ R z z = Q z z * R e f := by
  obtain ⟨u, hu, hu1, hun1⟩ := field_width width
  let d := Q z z / 2
  have hd : 2 * d = Q z z := by dsimp [d]; field_simp [two]
  have hpoly (s : K) (hs : s ≠ 0) :
      (2 * R e z) * s^2 + (R z z - Q z z * R e f) * s - 2 * d * R f z = 0 := by
    have hq := form_on_split Q hQ e f z he hf s (-d / s)
    rw [hef, hez, hfz] at hq
    have hpt : Q (s • e + (-d / s) • f + z) (s • e + (-d / s) • f + z) = 0 := by
      rw [hq, ← hd]
      field_simp [hs]
      ring
    have hr' := hr _ hpt
    rw [form_on_split R hR e f z (hr e he) (hr f hf)] at hr'
    have hh := congrArg (fun t : K => t * s) hr'
    have hs' : (-d / s) * s = -d := div_mul_cancel₀ _ hs
    linear_combination hh + (R e f * s) * hd - (2 * s * R e f + 2 * R f z) * hs'
  obtain ⟨h₁, h₂, _⟩ := quadratic_three_points two hu1 hun1
    (a := 2 * R e z) (b := R z z - Q z z * R e f) (c := -(2*d*R f z))
    (fun s hs => by simpa [sub_eq_add_neg] using hpoly s hs) hu
  exact ⟨(mul_eq_zero.mp h₁).resolve_left two, sub_eq_zero.mp h₂⟩

/-- The only quadratic forms vanishing on the isotropic cone are scalar multiples. -/
private theorem quadric_vanishing (two : (2 : K) ≠ 0)
    (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (Q R : Form K V) (hQ : Symmetric Q) (hR : Symmetric R)
    {e f : V} (he : Q e e = 0) (hf : Q f f = 0) (hef : Q e f = 1)
    (hr : ∀ v, Q v v = 0 → R v v = 0) : R = R e f • Q := by
  have hfe : Q f e = 1 := (hQ f e).trans hef
  apply form_eq_of_diagonal two _ _ hR (fun x y => by
    simp only [LinearMap.smul_apply, hQ x y])
  intro x
  obtain ⟨s, t, z, hez, hfz, hx⟩ := hyperbolic_complement Q hQ he hf hef x
  have h₁ := isotropic_test two width Q R hQ hR he hf hef hez hfz hr
  have h₂ := isotropic_test two width Q R hQ hR hf he hfe hfz hez hr
  rw [hx, form_on_split R hR e f z (hr e he) (hr f hf),
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    form_on_split Q hQ e f z he hf, hef, hez, hfz, h₁.1, h₂.1, h₁.2]
  ring

private theorem isotropic_separates (two : (2 : K) ≠ 0)
    (Q : Form K V) (hQ : Symmetric Q) {e f : V}
    (he : Q e e = 0) (hf : Q f f = 0) (hef : Q e f = 1)
    (l : V →ₗ[K] K) (hl : ∀ x, Q x x = 0 → l x = 0) : l = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨s, t, z, hez, hfz, hx⟩ := hyperbolic_complement Q hQ he hf hef x
  have hpt : Q ((1 : K) • e + (-(Q z z / 2)) • f + z)
      ((1 : K) • e + (-(Q z z / 2)) • f + z) = 0 := by
    rw [form_on_split Q hQ e f z he hf, hef, hez, hfz]
    field_simp [two]
    ring
  have hz := hl _ hpt
  simp only [map_add, map_smul, hl e he, hl f hf, smul_zero, zero_add] at hz
  simp [hx, hl e he, hl f hf, hz]

#print axioms exists_polar_determinant
#print axioms quadric_vanishing
#print axioms isotropic_separates


private abbrev Vec (K : Type*) (n : ℕ) := Fin n → K

private def left : Fin 6 → Fin 3 := ![0, 1, 2, 0, 0, 1]
private def right : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]

private def profile (x : Vec K 3) : Vec K 6 := fun i => x (left i) * x (right i)

private def dot {n : ℕ} (x : Vec K n) : Vec K n →ₗ[K] K :=
  { toFun := fun y => ∑ i, x i * y i
    map_add' := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }

private theorem dot_apply {n : ℕ} (x y : Vec K n) :
    dot x y = ∑ i, x i * y i := rfl

private theorem dot_comm {n : ℕ} (x y : Vec K n) : dot x y = dot y x := by
  simp only [dot_apply, mul_comm]

private theorem dot_single {n : ℕ} (x : Vec K n) (i : Fin n) :
    dot x (Pi.single i 1) = x i := by
  classical
  simp [dot_apply, Pi.single_apply, mul_ite]

private theorem dot_ne_zero {n : ℕ} {x : Vec K n} (hx : x ≠ 0) : dot x ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi := congrArg (fun l : Vec K n →ₗ[K] K => l (Pi.single i 1)) h
  simpa [dot_single] using hi

private theorem dual_is_dot {n : ℕ} (l : Vec K n →ₗ[K] K) : ∃ c, dot c = l := by
  refine ⟨fun i => l (Pi.single i 1), (Pi.basisFun K (Fin n)).ext ?_⟩
  intro i
  simp [Pi.basisFun_apply, dot_single]

private def entryForm (c : Vec K 6) (x y : Vec K 3) : K :=
  c 0 * x 0 * y 0 + c 1 * x 1 * y 1 + c 2 * x 2 * y 2 +
    (c 3 / 2) * (x 0 * y 1 + x 1 * y 0) +
    (c 4 / 2) * (x 0 * y 2 + x 2 * y 0) +
    (c 5 / 2) * (x 1 * y 2 + x 2 * y 1)

private def bilinearForm (c : Vec K 6) : Form K (Vec K 3) :=
  LinearMap.mk₂ K (entryForm c)
    (by intros; simp only [entryForm, Pi.add_apply]; ring)
    (by intros; simp only [entryForm, Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [entryForm, Pi.add_apply]; ring)
    (by intros; simp only [entryForm, Pi.smul_apply, smul_eq_mul]; ring)

private def associated : Vec K 6 →ₗ[K] Form K (Vec K 3) where
  toFun := bilinearForm
  map_add' c d := by
    apply LinearMap.ext₂
    intro x y
    change entryForm (c + d) x y = entryForm c x y + entryForm d x y
    simp only [entryForm, Pi.add_apply]
    ring
  map_smul' a c := by
    apply LinearMap.ext₂
    intro x y
    change entryForm (a • c) x y = a * entryForm c x y
    simp only [entryForm, Pi.smul_apply, smul_eq_mul]
    ring

private theorem associated_symm (c : Vec K 6) : Symmetric (associated c) := by
  intro x y
  change entryForm c x y = entryForm c y x
  simp only [entryForm]
  ring

private theorem associated_diagonal (two : (2 : K) ≠ 0) (c : Vec K 6) (x : Vec K 3) :
    associated c x x = dot c (profile x) := by
  change entryForm c x x = _
  simp [entryForm, dot_apply, profile, left, right, Fin.sum_univ_succ]
  field_simp [two]
  ring

private theorem associated_injective (two : (2 : K) ≠ 0) :
    Function.Injective (associated (K := K)) := by
  intro c d h
  funext i
  have hi := congrArg (fun Q : Form K (Vec K 3) =>
    Q (Pi.single (left i) 1) (Pi.single (right i) 1)) h
  change entryForm c _ _ = entryForm d _ _ at hi
  fin_cases i <;>
    simp [entryForm, left, right, Fin.reduceFinMk] at hi ⊢
  all_goals first | exact hi | exact (div_left_inj' two).mp hi

private theorem exists_smooth_in_subspace (two : (2 : K) ≠ 0)
    (S : Submodule K (Vec K 6)) (hdim : 2 ≤ Module.finrank K S) :
    ∃ c ∈ S, ∃ e g : Vec K 3, associated c e e = 0 ∧ associated c e g ≠ 0 := by
  have hS : S ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨a, ha, hane⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hb_ex : ∃ b ∈ S, b ∉ K ∙ a := by
    by_contra! h
    have hr := Submodule.finrank_mono (show S ≤ K ∙ a from h)
    rw [finrank_span_singleton hane] at hr
    omega
  obtain ⟨b, hb, hbnot⟩ := hb_ex
  let A := associated a
  let B := associated b
  have hA : A ≠ 0 := fun h =>
    hane (associated_injective two (by simpa [A] using h))
  have hBline (s : K) : B ≠ s • A := by
    intro h
    apply hbnot
    refine Submodule.mem_span_singleton.mpr ⟨s, associated_injective two ?_⟩
    rw [map_smul]
    exact h.symm
  obtain ⟨e, y, z, hdet⟩ :=
    exists_polar_determinant two A B (associated_symm a) (associated_symm b) hA hBline
  by_cases he : A e e = 0
  · by_cases hy : A e y = 0
    · refine ⟨a, ha, e, z, he, ?_⟩
      intro hz
      change A e z = 0 at hz
      exact hdet (by simp [hy, hz])
    · exact ⟨a, ha, e, y, he, hy⟩
  · let s := B e e / A e e
    let c := b - s • a
    have hcform (x w : Vec K 3) : associated c x w = B x w - s * A x w := by
      simp only [c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have hce : associated c e e = 0 := by
      rw [hcform, div_mul_cancel₀ _ he, sub_self]
    have hc_ex : ∃ g, associated c e g ≠ 0 := by
      by_contra! hc
      have hy := hc y
      have hz := hc z
      rw [hcform] at hy hz
      apply hdet
      rw [sub_eq_zero.mp hy, sub_eq_zero.mp hz]
      ring
    obtain ⟨g, hg⟩ := hc_ex
    exact ⟨c, S.sub_mem hb (S.smul_mem s ha), e, g, hce, hg⟩

private theorem span_profiles (two : (2 : K) ≠ 0) (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (c : Vec K 6) {e f : Vec K 3}
    (he : associated c e e = 0) (hf : associated c f f = 0) (hef : associated c e f = 1) :
    Submodule.span K (profile '' {x | associated c x x = 0}) = LinearMap.ker (dot c) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (associated_diagonal two c x).symm.trans hx
  · intro y hy
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ y).mp
    intro φ hφ
    obtain ⟨r, rfl⟩ := dual_is_dot φ
    have hr (x : Vec K 3) (hx : associated c x x = 0) : associated r x x = 0 := by
      rw [associated_diagonal two]
      exact (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hrc := quadric_vanishing two width (associated c) (associated r)
      (associated_symm c) (associated_symm r) he hf hef hr
    have hreq : r = associated r e f • c := associated_injective two (by rw [map_smul]; exact hrc)
    have hy' : dot c y = 0 := hy
    rw [hreq, dot_comm, map_smul, dot_comm y c, hy', smul_zero]

#print axioms exists_smooth_in_subspace
#print axioms span_profiles


/-- Choose five isotropic covectors whose profiles form a basis of the hyperplane. -/
private theorem five_profiles (two : (2 : K) ≠ 0) (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (c : Vec K 6) {e f : Vec K 3}
    (he : associated c e e = 0) (hf : associated c f f = 0) (hef : associated c e f = 1) :
    ∃ ell : Fin 5 → Vec K 3, (∀ i, associated c (ell i) (ell i) = 0) ∧
      Submodule.span K (Set.range fun i => profile (ell i)) = LinearMap.ker (dot c) := by
  classical
  let P := LinearMap.ker (dot c)
  have hc : c ≠ 0 := by
    intro hz
    simp [hz] at hef
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero (dot_ne_zero hc)
  have hdim : Module.finrank K P = 5 := by
    rw [Module.finrank_pi, Fintype.card_fin] at hd
    change Module.finrank K P + 1 = 6 at hd
    omega
  have hspan := span_profiles two width c he hf hef
  let gen : {x : Vec K 3 // associated c x x = 0} → P :=
    fun x => ⟨profile x, (associated_diagonal two c x).symm.trans x.property⟩
  have hgen : ⊤ ≤ Submodule.span K (Set.range gen) := by
    rw [top_le_iff]
    apply (Submodule.span_range_subtype_eq_top_iff P (fun x => (gen x).property)).mpr
    have hsets :
        (Set.range fun x : {x : Vec K 3 // associated c x x = 0} => profile x.val) =
          profile '' {x | associated c x x = 0} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    change Submodule.span K (Set.range fun x : {x : Vec K 3 // associated c x x = 0} =>
      profile x.val) = P
    rw [hsets]
    exact hspan
  let base := Module.Basis.ofSpan hgen
  let _ := base.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 K P)
  let reindex := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis base).symm.trans hdim)
  let b := base.reindex reindex
  have hb (i : Fin 5) : ∃ x, gen x = b i :=
    Module.Basis.ofSpan_subset hgen
      ⟨reindex.symm i, by simp only [b, Module.Basis.reindex_apply, base]⟩
  choose x hx using hb
  refine ⟨fun i => (x i).val, fun i => (x i).property, ?_⟩
  apply (Submodule.span_range_subtype_eq_top_iff P (fun i => (gen (x i)).property)).mp
  change Submodule.span K (Set.range fun i => gen (x i)) = ⊤
  simpa only [hx] using b.span_eq

private def squareCoeffs (x : Vec K 3) : Vec K 6 :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, 2 * x 0 * x 1, 2 * x 0 * x 2, 2 * x 1 * x 2]

private theorem dot_square (x z : Vec K 3) :
    dot (squareCoeffs x) (profile z) = (dot x z)^2 := by
  simp [dot_apply, profile, squareCoeffs, left, right, Fin.sum_univ_succ]
  ring

/-- The selected profiles retain the point separation of the full cone. -/
private theorem selected_profiles_separate (two : (2 : K) ≠ 0)
    (c : Vec K 6) {e f : Vec K 3}
    (he : associated c e e = 0) (hf : associated c f f = 0) (hef : associated c e f = 1)
    (ell : Fin 5 → Vec K 3)
    (hspan : Submodule.span K (Set.range fun i => profile (ell i)) = LinearMap.ker (dot c))
    (x : Vec K 3) (hx : ∀ i, dot (ell i) x = 0) : x = 0 := by
  have hzero i : dot (squareCoeffs x) (profile (ell i)) = 0 := by
    rw [dot_square, dot_comm, hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hle : LinearMap.ker (dot c) ≤ LinearMap.ker (dot (squareCoeffs x)) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hzero i
  by_contra hn
  apply dot_ne_zero hn
  apply isotropic_separates two (associated c) (associated_symm c) he hf hef
  intro z hz
  have hz' : profile z ∈ LinearMap.ker (dot c) := (associated_diagonal two c z).symm.trans hz
  have h : dot (squareCoeffs x) (profile z) = 0 := hle hz'
  rw [dot_square, pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

private theorem slot_covers (i j : Fin 3) :
    ∃ k : Fin 6, (left k = i ∧ right k = j) ∨ (left k = j ∧ right k = i) := by
  fin_cases i <;> fin_cases j <;> decide

private abbrev Product (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :=
  A →ₗ[K] A →ₗ[K] A

private theorem realizeEnvelope (μ : Product K (Vec K 3))
    (f : Vec K 3 →ₗ[K] Vec K 5) (decode : Vec K 5 →ₗ[K] Vec K 3)
    (hmul : ∀ x y, decode (f x * f y) = μ x y) :
    ∃ ν : Product K (Vec K 5),
      IsEvolutionAlgebra ν ∧
      (∀ i j : Fin 5, i ≠ j →
        ν (Pi.basisFun K (Fin 5) i) (Pi.basisFun K (Fin 5) j) = 0) ∧
      (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
      Annihilator.square ν ≤ LinearMap.range f := by
  let ν : Product K (Vec K 5) :=
    (LinearMap.mul K (Vec K 5)).compr₂ (f.comp decode)
  have hnat (i j : Fin 5) (hij : i ≠ j) :
      ν (Pi.basisFun K (Fin 5) i) (Pi.basisFun K (Fin 5) j) = 0 := by
    simp only [Pi.basisFun_apply]
    change f (decode ((Pi.single i 1 : Vec K 5) * Pi.single j 1)) = 0
    have hdisjoint : (Pi.single i 1 : Vec K 5) * Pi.single j 1 = 0 := by
      rw [← Pi.single_mul_left, Pi.single_eq_of_ne hij, mul_zero, Pi.single_zero]
    simp [hdisjoint]
  refine ⟨ν, ⟨?_, Fin 5, Pi.basisFun K (Fin 5), hnat⟩, hnat, ?_, ?_⟩
  · intro x y
    change f (decode (x * y)) = f (decode (y * x))
    rw [mul_comm]
  · intro x y
    change f (μ x y) = f (decode (f x * f y))
    rw [hmul]
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨decode (x * y), rfl⟩

private theorem coordinateEnvelope (two : (2 : K) ≠ 0)
    (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (μ : Product K (Vec K 3)) (comm : ∀ x y, μ x y = μ y x) :
    ∃ (ν : Product K (Vec K 5)) (f : Vec K 3 →ₗ[K] Vec K 5),
      IsEvolutionAlgebra ν ∧
      (∀ i j : Fin 5, i ≠ j →
        ν (Pi.basisFun K (Fin 5) i) (Pi.basisFun K (Fin 5) j) = 0) ∧
      Function.Injective f ∧ (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
      Annihilator.square ν ≤ LinearMap.range f := by
  classical
  let b := Pi.basisFun K (Fin 3)
  let products (j : Fin 6) := μ (b (left j)) (b (right j))
  let multiply : Vec K 6 →ₗ[K] Vec K 3 := (Pi.basisFun K (Fin 6)).constr K products
  have hmultiply (z : Vec K 6) : multiply z = ∑ j, z j • products j := by
    simp [multiply, Pi.basisFun_equivFun]
  have hker : 2 ≤ Module.finrank K (LinearMap.ker multiply) := by
    have hrank := multiply.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hrank
    have hle := (LinearMap.range multiply).finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hc, e, g, he, hg⟩ := exists_smooth_in_subspace two (LinearMap.ker multiply) hker
  obtain ⟨u, hu, heu⟩ := hyperbolic_partner two (associated c) (associated_symm c) he hg
  obtain ⟨ell, _, hspan⟩ := five_profiles two width c he hu heu
  let row (k : Fin 3) : Vec K 6 := fun j => products j k
  have hrow (k : Fin 3) : dot c (row k) = 0 := by
    have hz : multiply c = 0 := hc
    have h := congrFun hz k
    simpa [hmultiply, dot_apply, row, Finset.sum_apply, smul_eq_mul] using h
  have hexpand (k : Fin 3) :
      ∃ w : Fin 5 → K, (∑ i, w i • profile (ell i)) = row k := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hspan]
    exact hrow k
  choose coeff hcoeff using hexpand
  let value (i : Fin 5) : Vec K 3 := fun k => coeff k i
  let f : Vec K 3 →ₗ[K] Vec K 5 := LinearMap.pi fun i => dot (ell i)
  let decode : Vec K 5 →ₗ[K] Vec K 3 := (Pi.basisFun K (Fin 5)).constr K value
  have hf (i : Fin 5) (x : Vec K 3) : f x i = dot (ell i) x := rfl
  have hf_basis (i : Fin 5) (j : Fin 3) : f (b j) i = ell i j := by
    rw [hf, Pi.basisFun_apply, dot_single]
  have hdecode (z : Vec K 5) : decode z = ∑ i, z i • value i := by
    simp [decode, Pi.basisFun_equivFun]
  have hslot (j : Fin 6) : decode (f (b (left j)) * f (b (right j))) = products j := by
    funext k
    have hk := congrFun (hcoeff k) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profile, row] at hk
    rw [hdecode]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hf_basis, value]
    simpa only [mul_comm] using hk
  have hbilinear : ((LinearMap.mul K (Vec K 5)).compr₂ decode).compl₁₂ f f = μ := by
    apply LinearMap.ext_basis b b
    intro i j
    change decode (f (b i) * f (b j)) = μ (b i) (b j)
    obtain ⟨k, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := slot_covers i j
    · simpa only [products, hi, hj] using hslot k
    · simpa only [products, hi, hj, mul_comm, comm (b j) (b i)] using hslot k
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply selected_profiles_separate two c he hu heu ell hspan x
    intro i
    rw [← hf, hx]
    rfl
  have hmul (x y : Vec K 3) : decode (f x * f y) = μ x y :=
    congrArg (fun m : Product K (Vec K 3) => m x y) hbilinear
  obtain ⟨ν, hevol, hnat, hprod, hsquare⟩ := realizeEnvelope μ f decode hmul
  exact ⟨ν, f, hevol, hnat, hinj, hprod, hsquare⟩

/-- Every commutative bilinear product in dimension three over a field of odd
characteristic or characteristic zero with at least four elements embeds in a
five-dimensional evolution algebra. The image contains the span of all target products. -/
theorem five_dimensional_envelope (two : (2 : K) ≠ 0)
    (width : (4 : Cardinal) ≤ Cardinal.mk K)
    (μ : Product K V) (hdim : Module.finrank K V = 3) (comm : ∀ x y, μ x y = μ y x) :
    ∃ (ν : Product K (Fin 5 → K)) (f : V →ₗ[K] (Fin 5 → K)),
      Module.finrank K (Fin 5 → K) = 5 ∧ IsEvolutionAlgebra ν ∧
      (∀ i j : Fin 5, i ≠ j →
        ν (Pi.basisFun K (Fin 5) i) (Pi.basisFun K (Fin 5) j) = 0) ∧
      Function.Injective f ∧ (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
      Annihilator.square ν ≤ LinearMap.range f := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_eq_succ hdim
  let E := (Module.finBasisOfFinrankEq K V hdim).equivFun
  let μ' : Product K (Vec K 3) :=
    (μ.compr₂ E.toLinearMap).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hcomm' (x y : Vec K 3) : μ' x y = μ' y x :=
    congrArg E (comm (E.symm x) (E.symm y))
  obtain ⟨ν, f, hevol, hnat, hinj, hmul, hsquare⟩ := coordinateEnvelope two width μ' hcomm'
  refine ⟨ν, f.comp E.toLinearMap, by simp, hevol, hnat, hinj.comp E.injective, ?_, ?_⟩
  · intro x y
    simpa [μ'] using hmul (E x) (E y)
  · intro z hz
    obtain ⟨w, rfl⟩ := hsquare hz
    exact ⟨E.symm w, by simp⟩

end D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope
