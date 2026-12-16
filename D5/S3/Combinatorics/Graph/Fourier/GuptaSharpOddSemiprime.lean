/- GID: D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime
   generality: G
   mirror - B: D5/B/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime
   mirror - E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sharp fixed cyclic labelings of simple graphs at distinct odd semiprime orders. -/

import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The distinct odd semiprime branch of Gupta et al., *Additive energy and Fourier
complexity of graphs*, Question 12.1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped ComplexConjugate
open D5.S3.Quantum.Dynamics.PolygonalFourierCouplings (transform)
open D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

namespace D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime

open GuptaSharpSpectralEquality

/-! ### Independent Boolean ranges -/

private theorem ordered {T : Type*} (k : T → ℝ) (h : ∃ u v, k u ≠ k v) :
    ∃ u v, k u < k v := by
  obtain ⟨u, v, huv⟩ := h
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨u, v, hlt⟩
  · exact ⟨v, u, hgt⟩

private theorem sum_range_three {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    (hf : ∃ x x', f x ≠ f x') (hg : ∃ y y', g y ≠ g y') :
    ∃ a ∈ Set.range (fun z : X × Y ↦ f z.1 + g z.2),
      ∃ b ∈ Set.range (fun z : X × Y ↦ f z.1 + g z.2),
        ∃ c ∈ Set.range (fun z : X × Y ↦ f z.1 + g z.2), a < b ∧ b < c := by
  obtain ⟨x, x', hx⟩ := ordered f hf
  obtain ⟨y, y', hy⟩ := ordered g hg
  exact ⟨f x + g y, ⟨(x, y), rfl⟩,
    f x' + g y, ⟨(x', y), rfl⟩,
    f x' + g y', ⟨(x', y'), rfl⟩,
    add_lt_add_left hx _, add_lt_add_right hy _⟩

private theorem boolean_sum_forces_constant {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    (h : ∀ x y, f x + g y = 0 ∨ f x + g y = 1) :
    (∀ x x', f x = f x') ∨ (∀ y y', g y = g y') := by
  by_contra! hc
  obtain ⟨a, ⟨⟨x, y⟩, rfl⟩, b, ⟨⟨x', y'⟩, rfl⟩, c, ⟨⟨x'', y''⟩, rfl⟩, hab, hbc⟩ :=
    sum_range_three f g hc.1 hc.2
  rcases h x y with ha | ha <;>
    rcases h x' y' with hb | hb <;>
    rcases h x'' y'' with hc | hc <;>
    linarith only [ha, hb, hc, hab, hbc]

private theorem boolean_slices_exclude_two_variations {D X Y : Type*}
    (F : D → X → ℝ) (H : Y → ℝ)
    (h : ∀ d x y, F d x + H y = 0 ∨ F d x + H y = 1)
    (hF : ∃ d x x', F d x ≠ F d x') :
    ∀ y y', H y = H y' := by
  obtain ⟨d, x, x', hxx'⟩ := hF
  exact (boolean_sum_forces_constant (F d) H (h d)).resolve_left (fun hc ↦ hxx' (hc x x'))

/-! ### Unit orbits in the CRT coordinates -/

section Product

variable {K L : Type*} [Field K] [Field L]

private theorem eq_zero_of_neg_fixed {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {x : F} (h : -x = x) : x = 0 := by
  refine (mul_eq_zero.mp (show (2 : F) * x = 0 from ?_)).resolve_left h2
  rw [two_mul]
  exact (congrArg (· + x) h).symm.trans (neg_add_cancel x)

private theorem product_orbit_signs (hK : (2 : K) ≠ 0) (hL : (2 : L) ≠ 0)
    (T : K × L → K × L) (hinv : Function.Involutive T)
    (heq : ∀ (u : Kˣ) (v : Lˣ) (x : K × L),
      T ((u : K) * x.1, (v : L) * x.2) = ((u : K) * (T x).1, (v : L) * (T x).2)) :
    ∃ (a c : K) (b d : L),
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
      (∀ x, T (x, 0) = (a * x, 0)) ∧
      (∀ y, T (0, y) = (0, b * y)) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → T (x, y) = (c * x, d * y)) := by
  have hxzero (x : K) (y : L) : (T (x, y)).1 = 0 ↔ x = 0 := by
    have h := heq (-1) 1 (x, y)
    simp only [Units.val_neg, Units.val_one, neg_one_mul, one_mul] at h
    constructor
    · intro hz
      have ht : T (-x, y) = T (x, y) := by rw [h]; ext <;> simp [hz]
      exact eq_zero_of_neg_fixed hK (congrArg Prod.fst (hinv.injective ht))
    · rintro rfl
      simp only [neg_zero] at h
      exact eq_zero_of_neg_fixed hK (congrArg Prod.fst h.symm)
  have hyzero (x : K) (y : L) : (T (x, y)).2 = 0 ↔ y = 0 := by
    have h := heq 1 (-1) (x, y)
    simp only [Units.val_neg, Units.val_one, neg_one_mul, one_mul] at h
    constructor
    · intro hz
      have ht : T (x, -y) = T (x, y) := by rw [h]; ext <;> simp [hz]
      exact eq_zero_of_neg_fixed hL (congrArg Prod.snd (hinv.injective ht))
    · rintro rfl
      simp only [neg_zero] at h
      exact eq_zero_of_neg_fixed hL (congrArg Prod.snd h.symm)
  let a := (T (1, 0)).1
  let b := (T (0, 1)).2
  let c := (T (1, 1)).1
  let d := (T (1, 1)).2
  have ha (x : K) : T (x, 0) = (a * x, 0) := by
    by_cases hx : x = 0
    · subst x
      exact Prod.ext (by simpa using (hxzero 0 0).2 rfl) ((hyzero 0 0).2 rfl)
    · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hx
      simpa [a, (hyzero 1 0).2 rfl, mul_comm] using heq u 1 (1, 0)
  have hb (y : L) : T (0, y) = (0, b * y) := by
    by_cases hy : y = 0
    · subst y
      exact Prod.ext ((hxzero 0 0).2 rfl) (by simpa using (hyzero 0 0).2 rfl)
    · obtain ⟨v, rfl⟩ := isUnit_iff_ne_zero.mpr hy
      simpa [b, (hxzero 0 1).2 rfl, mul_comm] using heq 1 v (0, 1)
  have hm (x : K) (y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
      T (x, y) = (c * x, d * y) := by
    obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hx
    obtain ⟨v, rfl⟩ := isUnit_iff_ne_zero.mpr hy
    simpa [c, d, mul_comm] using heq u v (1, 1)
  have hc0 : c ≠ 0 := fun hc ↦ one_ne_zero ((hxzero 1 1).1 hc)
  have hd0 : d ≠ 0 := fun hd ↦ one_ne_zero ((hyzero 1 1).1 hd)
  have haa := hinv (1, 0)
  rw [ha 1, mul_one, ha a] at haa
  have hbb := hinv (0, 1)
  rw [hb 1, mul_one, hb b] at hbb
  have hmm := hinv (1, 1)
  rw [hm 1 1 one_ne_zero one_ne_zero, mul_one, mul_one, hm c d hc0 hd0] at hmm
  refine ⟨a, c, b, d, ?_, ?_, ?_, ?_, ha, hb, hm⟩
  · simpa [pow_two] using eq_or_eq_neg_of_sq_eq_sq a 1
      (by simpa [pow_two] using congrArg Prod.fst haa)
  · simpa [pow_two] using eq_or_eq_neg_of_sq_eq_sq b 1
      (by simpa [pow_two] using congrArg Prod.snd hbb)
  · simpa [pow_two] using eq_or_eq_neg_of_sq_eq_sq c 1
      (by simpa [pow_two] using congrArg Prod.fst hmm)
  · simpa [pow_two] using eq_or_eq_neg_of_sq_eq_sq d 1
      (by simpa [pow_two] using congrArg Prod.snd hmm)

end Product

section CRT

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem crt_orbit_signs (hpq : p.Coprime q)
    (hp : (2 : ZMod p) ≠ 0) (hq : (2 : ZMod q) ≠ 0)
    (τ : ZMod (p * q) → ZMod (p * q)) (hinv : Function.Involutive τ)
    (heq : ∀ (u : (ZMod (p * q))ˣ) z, τ ((u : ZMod (p * q)) * z) = (u : ZMod (p * q)) * τ z) :
    let e := ZMod.chineseRemainder hpq
    let T := fun z ↦ e (τ (e.symm z))
    ∃ (a c : ZMod p) (b d : ZMod q),
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
      (∀ x, T (x, 0) = (a * x, 0)) ∧
      (∀ y, T (0, y) = (0, b * y)) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → T (x, y) = (c * x, d * y)) := by
  dsimp only
  let e := ZMod.chineseRemainder hpq
  change ∃ (a c : ZMod p) (b d : ZMod q), _
  apply product_orbit_signs hp hq (fun z ↦ e (τ (e.symm z)))
  · intro z
    simp only [e.symm_apply_apply, hinv (e.symm z), e.apply_symm_apply]
  · intro u v z
    let uv := (MulEquiv.prodUnits (M := ZMod p) (N := ZMod q)).symm (u, v)
    let w := Units.map e.symm.toMonoidHom uv
    have hw : (w : ZMod (p * q)) = e.symm ((u : ZMod p), (v : ZMod q)) := rfl
    change e (τ (e.symm (((u : ZMod p), (v : ZMod q)) * z))) =
      ((u : ZMod p), (v : ZMod q)) * e (τ (e.symm z))
    rw [map_mul, ← hw, heq, map_mul, hw, e.apply_symm_apply]

end CRT

/-! ### Diagonal fibers and sign exclusion -/

section
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L]

private theorem coefficient_eq_zero {T : K × L → K × L} {C : K × L → ℂ}
    (hdiag : ∀ w, ∑ z ∈ univ with T z - z = w, C z = 0)
    (z : K × L)
    (hunique : ∀ w, T w - w = T z - z → C w ≠ 0 → w = z) :
    C z = 0 := by
  rw [← hdiag (T z - z)]
  symm
  exact sum_eq_single z (fun w hw hne ↦ by
    by_contra hc
    exact hne (hunique w (mem_filter.mp hw).2 hc))
    (fun hz ↦ by simp at hz)

private theorem negative_delta_injective {F : Type*} [Field F] (h₂ : (2 : F) ≠ 0) :
    Function.Injective (fun x : F ↦ -x - x) := by
  have h (x : F) : -x - x = -(2 : F) * x := by ring
  intro x y hxy
  change - x - x = -y - y at hxy
  rw [h, h] at hxy
  exact mul_left_cancel₀ (neg_ne_zero.mpr h₂) hxy

private theorem diagonal_sign_cases {T : K × L → K × L} {C : K × L → ℂ}
    (hK : (2 : K) ≠ 0) (hL : (2 : L) ≠ 0)
    (hdiag : ∀ w, ∑ z ∈ univ with T z - z = w, C z = 0)
    {a c : K} {b d : L}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hA : ∀ x, T (x, 0) = (a * x, 0)) (hB : ∀ y, T (0, y) = (0, b * y))
    (hM : ∀ x y, x ≠ 0 → y ≠ 0 → T (x, y) = (c * x, d * y)) :
    (∀ z, C z ≠ 0 → T z = z) ∨
    (∀ z, C z ≠ 0 → T z = (z.1, -z.2) ∨ (z.1 = 0 ∧ T z = z)) ∨
    (∀ z, C z ≠ 0 → T z = (-z.1, z.2) ∨ (z.2 = 0 ∧ T z = z)) := by
  have hzero : T (0, 0) = (0, 0) := by simp [hA]
  have iK := negative_delta_injective hK
  have iL := negative_delta_injective hL
  have nk (x : K) (hx : x ≠ 0) : -x - x ≠ 0 :=
    fun h ↦ hx (iK (by simpa using h))
  have nl (y : L) (hy : y ≠ 0) : -y - y ≠ 0 :=
    fun h ↦ hy (iL (by simpa using h))
  have killMixed (hc' : c = -1) (hd' : d = -1) (x : K) (y : L)
      (hx : x ≠ 0) (hy : y ≠ 0) : C (x, y) = 0 := by
    apply coefficient_eq_zero hdiag
    rintro ⟨u, v⟩ huv _
    rw [hM x y hx hy, hc', hd'] at huv
    have h₁ := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    by_cases hu : u = 0
    · subst u
      exact (nk x hx (by simpa [hB] using h₁.symm)).elim
    by_cases hv : v = 0
    · subst v
      exact (nl y hy (by simpa [hA] using h₂.symm)).elim
    rw [hM u v hu hv, hc', hd'] at huv
    exact Prod.ext (iK (by simpa using congrArg Prod.fst huv)) (iL (by simpa using congrArg Prod.snd huv))
  have killA (ha' : a = -1)
      (hm : ∀ x y, x ≠ 0 → y ≠ 0 → C (x, y) ≠ 0 → c = 1 ∨ d = -1)
      (x : K) (hx : x ≠ 0) : C (x, 0) = 0 := by
    apply coefficient_eq_zero hdiag
    rintro ⟨u, v⟩ huv hactive
    rw [hA x, ha'] at huv
    by_cases hu : u = 0
    · subst u
      have h := congrArg Prod.fst huv
      exact (nk x hx (by simpa [hB] using h.symm)).elim
    by_cases hv : v = 0
    · subst v
      rw [hA u, ha'] at huv
      exact Prod.ext (iK (by simpa using congrArg Prod.fst huv)) rfl
    rw [hM u v hu hv] at huv
    rcases hm u v hu hv hactive with he | he
    · rw [he] at huv
      have h := congrArg Prod.fst huv
      exact (nk x hx (by simpa using h.symm)).elim
    · rw [he] at huv
      have h := congrArg Prod.snd huv
      exact (nl v hv (by simpa using h)).elim
  have killB (hb' : b = -1)
      (hm : ∀ x y, x ≠ 0 → y ≠ 0 → C (x, y) ≠ 0 → d = 1 ∨ c = -1)
      (y : L) (hy : y ≠ 0) : C (0, y) = 0 := by
    apply coefficient_eq_zero hdiag
    rintro ⟨u, v⟩ huv hactive
    rw [hB y, hb'] at huv
    by_cases hv : v = 0
    · subst v
      have h := congrArg Prod.snd huv
      exact (nl y hy (by simpa [hA] using h.symm)).elim
    by_cases hu : u = 0
    · subst u
      rw [hB v, hb'] at huv
      exact Prod.ext rfl (iL (by simpa using congrArg Prod.snd huv))
    rw [hM u v hu hv] at huv
    rcases hm u v hu hv hactive with he | he
    · rw [he] at huv
      have h := congrArg Prod.snd huv
      exact (nl y hy (by simpa using h.symm)).elim
    · rw [he] at huv
      have h := congrArg Prod.fst huv
      exact (nk u hu (by simpa using h)).elim
  have posA (hm : ∀ x y, x ≠ 0 → y ≠ 0 → C (x, y) ≠ 0 → c = 1 ∨ d = -1)
      (x : K) (hx : C (x, 0) ≠ 0) : T (x, 0) = (x, 0) := by
    by_cases h : x = 0
    · subst x
      exact hzero
    rcases ha with ha | ha
    · simp [hA, ha]
    · exact (hx (killA ha hm x h)).elim
  have posB (hm : ∀ x y, x ≠ 0 → y ≠ 0 → C (x, y) ≠ 0 → d = 1 ∨ c = -1)
      (y : L) (hy : C (0, y) ≠ 0) : T (0, y) = (0, y) := by
    by_cases h : y = 0
    · subst y
      exact hzero
    rcases hb with hb | hb
    · simp [hB, hb]
    · exact (hy (killB hb hm y h)).elim
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · left
    rintro ⟨x, y⟩ h
    by_cases hx : x = 0
    · subst x
      exact posB (fun _ _ _ _ _ ↦ Or.inl hd) y h
    by_cases hy : y = 0
    · subst y
      exact posA (fun _ _ _ _ _ ↦ Or.inl hc) x h
    simp [hM x y hx hy, hc, hd]
  · right; left
    rintro ⟨x, y⟩ h
    by_cases hx : x = 0
    · subst x
      rcases hb with hb | hb
      · exact Or.inr ⟨rfl, by simp [hB, hb]⟩
      · exact Or.inl (by simp [hB, hb])
    by_cases hy : y = 0
    · subst y
      exact Or.inl (by simpa using posA (fun _ _ _ _ _ ↦ Or.inl hc) x h)
    exact Or.inl (by simp [hM x y hx hy, hc, hd])
  · right; right
    rintro ⟨x, y⟩ h
    by_cases hy : y = 0
    · subst y
      rcases ha with ha | ha
      · exact Or.inr ⟨rfl, by simp [hA, ha]⟩
      · exact Or.inl (by simp [hA, ha])
    by_cases hx : x = 0
    · subst x
      exact Or.inl (by simpa using posB (fun _ _ _ _ _ ↦ Or.inl hd) y h)
    exact Or.inl (by simp [hM x y hx hy, hc, hd])
  · left
    rintro ⟨x, y⟩ h
    by_cases hx : x = 0
    · subst x
      exact posB (fun _ _ _ _ _ ↦ Or.inr hc) y h
    by_cases hy : y = 0
    · subst y
      exact posA (fun _ _ _ _ _ ↦ Or.inr hd) x h
    exact (h (killMixed hc hd x y hx hy)).elim

end

/-! ### Inverse Fourier kernels and orthogonality -/

section FourierKernels

variable {N : ℕ} [NeZero N]

private theorem supported_inverse (A : Matrix (ZMod N) (ZMod N) ℚ) (τ : ZMod N → ZMod N)
    (hs : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j) (x y : ZMod N) :
    (A x y : ℂ) = (N : ℂ)⁻¹ * ∑ j : ZMod N,
      fourierMatrix A (τ j) j * ZMod.stdAddChar (τ j * x - j * y) := by
  rw [fourierMatrix_inverse A x y]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  refine sum_congr rfl fun j _ ↦ sum_eq_single (τ j) (fun i _ hi ↦ ?_) (by simp)
  rw [not_ne_iff.mp (mt (hs i j) hi), zero_mul]

private theorem normalize_diagonal {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L]
    (e : ZMod N ≃+* K × L) (A : Matrix (ZMod N) (ZMod N) ℚ) (τ : ZMod N → ZMod N)
    (hdiag : ∀ x, A x x = 0) (hs : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j)
    (w : K × L) :
    ∑ z ∈ univ with e (τ (e.symm z)) - z = w,
      fourierMatrix A (τ (e.symm z)) (e.symm z) = 0 := by
  rw [sum_filter]
  have h := sum_diagonal_fiber_eq_zero A hdiag τ hs (e.symm w)
  rw [sum_filter] at h
  rw [← h]
  apply Fintype.sum_equiv e.toEquiv.symm
  intro z
  congr 1
  apply propext
  exact ⟨fun hz ↦ e.injective (by simpa [map_sub] using hz),
    fun hz ↦ by simpa [map_sub] using congrArg e hz⟩

private theorem kernel_of_multiplier (A : Matrix (ZMod N) (ZMod N) ℚ) (a : ZMod N)
    (hs : ∀ i j, fourierMatrix A i j ≠ 0 → i = a * j) :
    ∀ x y, A x y = A 0 (y - a * x) := by
  intro x y
  have h₁ := supported_inverse A (a * ·) hs x y
  have h₂ := supported_inverse A (a * ·) hs 0 (y - a * x)
  have h (j : ZMod N) : (a * j) * x - j * y = (a * j) * 0 - j * (y - a * x) := by ring
  exact Rat.cast_injective (α := ℂ) (h₁.trans (by simpa only [← h] using h₂.symm))

section Mixed

variable {K L : Type*} [Field K] [Field L]

private theorem sum_diff_surjective (hL : (2 : L) ≠ 0) (s t : L) :
    ∃ u v : L, v + u = s ∧ v - u = t := by
  refine ⟨(s - t)/2, (s + t)/2, ?_, ?_⟩ <;> field_simp <;> ring

private theorem two_sign_kernel (e : ZMod N ≃+* K × L) (hL : (2 : L) ≠ 0)
    (A : Matrix (ZMod N) (ZMod N) ℚ) (τ : ZMod N → ZMod N)
    (hs : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j)
    (hBool : ∀ x y, A x y = 0 ∨ A x y = 1)
    (hshape : ∀ j, fourierMatrix A (τ j) j ≠ 0 →
      e (τ j) = ((e j).1, -(e j).2) ∨ ((e j).1 = 0 ∧ e (τ j) = e j)) :
    (∀ x y, A x y = A 0 (y - e.symm (1, -1) * x)) ∨
    (∀ x y, A x y = A 0 (y - x)) := by
  classical
  let C (j : ZMod N) := fourierMatrix A (τ j) j
  let negative (j : ZMod N) : Prop := (e (τ j)).2 = -(e j).2
  let f (d : K) (s : L) : ℂ := (N : ℂ)⁻¹ * ∑ j : ZMod N,
    if negative j then C j * ZMod.stdAddChar (-(j * e.symm (d, s))) else 0
  let g (t : L) : ℂ := (N : ℂ)⁻¹ * ∑ j : ZMod N,
    if negative j then 0 else C j * ZMod.stdAddChar (-(j * e.symm (0, t)))
  let F (d : K) (s : L) : ℝ := (f d s).re
  let H (t : L) : ℝ := (g t).re
  have split_complex (x y : ZMod N) :
      (A x y : ℂ) = f ((e y).1 - (e x).1) ((e y).2 + (e x).2) + g ((e y).2 - (e x).2) := by
    rw [supported_inverse A τ hs x y]
    simp only [f, g, ← mul_add, ← sum_add_distrib]
    apply congrArg ((N : ℂ)⁻¹ * ·)
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : C j = 0
    · simp [C, hj] at *
    have hj' : fourierMatrix A (τ j) j ≠ 0 := hj
    change C j * ZMod.stdAddChar (τ j * x - j * y) = _
    by_cases hn : negative j
    · have he : e (τ j) = ((e j).1, -(e j).2) := by
        rcases hshape j hj' with he | ⟨_, he⟩
        · exact he
        · exact Prod.ext (show (e (τ j)).1 = (e j).1 from congrArg Prod.fst he) hn
      rw [ite_eq_left hn, ite_eq_left hn, add_zero]
      congr 2
      apply e.injective
      simp only [map_sub, map_mul, map_neg, e.apply_symm_apply, he]
      apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_neg, Prod.snd_neg] <;> ring
    · obtain ⟨hz, he⟩ := (hshape j hj').resolve_left (fun h ↦ hn (congrArg Prod.snd h))
      rw [ite_eq_right hn, ite_eq_right hn, zero_add]
      congr 2
      apply e.injective
      simp only [map_sub, map_mul, map_neg, e.apply_symm_apply, he]
      apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul, Prod.fst_neg, Prod.snd_neg, hz] <;> ring
  have split_real (x y : ZMod N) :
      (A x y : ℝ) = F ((e y).1 - (e x).1) ((e y).2 + (e x).2) + H ((e y).2 - (e x).2) := by
    simpa [F, H] using congrArg Complex.re (split_complex x y)
  have hrange (d : K) (s t : L) : F d s + H t = 0 ∨ F d s + H t = 1 := by
    obtain ⟨u, v, hs, ht⟩ := sum_diff_surjective hL s t
    have h := split_real (e.symm (0, u)) (e.symm (d, v))
    simp only [e.apply_symm_apply, sub_zero, hs, ht] at h
    rcases hBool (e.symm (0, u)) (e.symm (d, v)) with hA | hA
    · left
      simpa [hA] using h.symm
    · right
      simpa [hA] using h.symm
  by_cases hF : ∃ d s s', F d s ≠ F d s'
  · left
    have hH := boolean_slices_exclude_two_variations F H hrange hF
    intro x y
    apply Rat.cast_injective (α := ℝ)
    rw [split_real x y, split_real 0 (y - e.symm (1, -1) * x)]
    simp only [map_zero, map_sub, map_mul, e.apply_symm_apply, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_mul, Prod.snd_mul, one_mul, neg_one_mul, Prod.fst_zero, Prod.snd_zero,
      sub_zero, add_zero, sub_neg_eq_add]
    rw [hH ((e y).2 - (e x).2) ((e y).2 + (e x).2)]
  · right
    push Not at hF
    intro x y
    apply Rat.cast_injective (α := ℝ)
    rw [split_real x y, split_real 0 (y - x)]
    simp only [map_zero, map_sub, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
      sub_zero, add_zero]
    rw [hF ((e y).1 - (e x).1) ((e y).2 + (e x).2) ((e y).2 - (e x).2)]

end Mixed

private theorem stdAddChar_orthogonality {z : ZMod N} (hz : z ≠ 0) :
    ∑ x : ZMod N, ZMod.stdAddChar (z * x) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hz)

private theorem multiplier_of_kernel (A : Matrix (ZMod N) (ZMod N) ℚ) (a : ZMod N)
    (h : ∀ x y, A x y = A 0 (y - a * x)) :
    ∀ i j, fourierMatrix A i j ≠ 0 → i = a * j := by
  intro i j hij
  by_contra hne
  apply hij
  have hrow (x : ZMod N) :
      ∑ y : ZMod N, (A x y : ℂ) * ZMod.stdAddChar (j * y - i * x) =
        ZMod.stdAddChar ((a * j - i) * x) *
          ∑ t : ZMod N, (A 0 t : ℂ) * ZMod.stdAddChar (j * t) := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.subRight (a * x))
    intro y
    change (A x y : ℂ) * ZMod.stdAddChar (j * y - i * x) =
      ZMod.stdAddChar ((a * j - i) * x) * ((A 0 (y - a * x) : ℂ) * ZMod.stdAddChar (j * (y - a * x)))
    rw [h x y, mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [fourierMatrix, hrow, ← sum_mul]
  rw [stdAddChar_orthogonality (sub_ne_zero.mpr (Ne.symm hne)), zero_mul, mul_zero]

end FourierKernels

/-! ### Classification of sparse Boolean adjacency matrices -/

private theorem odd_prime_two_ne_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have he : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd
  exact (by decide : ¬ Odd (2 : ℕ)) (he ▸ hodd)

private theorem sparse_semiprime_kernel {p q : ℕ} [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (A : Matrix (ZMod (p * q)) (ZMod (p * q)) ℚ) (hSymm : A.IsSymm)
    (hDiag : ∀ x, A x x = 0) (hBool : ∀ x y, A x y = 0 ∨ A x y = 1)
    (h00 : fourierMatrix A 0 0 ≠ 0) (hSparse : SparseColumns (fourierMatrix A)) :
    ∃ a : ZMod (p * q), a * a = 1 ∧ ∀ x y, A x y = A 0 (y - a * x) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let hcop := (Nat.coprime_primes hp hq).mpr hpq
  let e := ZMod.chineseRemainder hcop
  have hp₂ := odd_prime_two_ne_zero hp hpo
  have hq₂ := odd_prime_two_ne_zero hq hqo
  obtain ⟨τ, hInv, _, hEq, _, hSupport⟩ := exists_frequency_involution A hSymm hSparse h00
  have hs (i j) (h : fourierMatrix A i j ≠ 0) := ((hSupport i j).1 h).1
  have hdiag := normalize_diagonal e A τ hDiag hs
  obtain ⟨a, c, b, d, ha, hb, hc, hd, hA, hB, hM⟩ := crt_orbit_signs hcop hp₂ hq₂ τ hInv hEq
  have hcases := diagonal_sign_cases hp₂ hq₂ hdiag ha hb hc hd hA hB hM
  have atOne (h : ∀ x y, A x y = A 0 (y - x)) :
      ∃ a : ZMod (p * q), a * a = 1 ∧ ∀ x y, A x y = A 0 (y - a * x) :=
    ⟨1, one_mul _, by simpa only [one_mul] using h⟩
  rcases hcases with hpos | hneg | hrev
  · apply atOne
    simpa only [one_mul] using kernel_of_multiplier A 1 (fun i j h ↦ by
      rw [one_mul, hs i j h]
      apply e.injective
      simpa only [e.symm_apply_apply] using hpos (e j)
        (by simpa only [e.symm_apply_apply, hs i j h] using h))
  · have h (j) (hj : fourierMatrix A (τ j) j ≠ 0) :
        e (τ j) = ((e j).1, -(e j).2) ∨ ((e j).1 = 0 ∧ e (τ j) = e j) := by
      simpa only [e.symm_apply_apply] using hneg (e j) (by simpa only [e.symm_apply_apply] using hj)
    rcases two_sign_kernel e hq₂ A τ hs hBool h with h | h
    · refine ⟨e.symm (1, -1), e.injective ?_, h⟩
      simp [Prod.mul_def]
    · exact atOne h
  · let e' := e.trans (RingEquiv.prodComm : ZMod p × ZMod q ≃+* ZMod q × ZMod p)
    have h (j) (hj : fourierMatrix A (τ j) j ≠ 0) :
        e' (τ j) = ((e' j).1, -(e' j).2) ∨ ((e' j).1 = 0 ∧ e' (τ j) = e' j) := by
      have hj' := hrev (e j) (by simpa only [e.symm_apply_apply] using hj)
      simp only [e.symm_apply_apply] at hj'
      rcases hj' with hj' | ⟨hz, hj'⟩
      · exact Or.inl (congrArg Prod.swap hj')
      · exact Or.inr ⟨hz, congrArg Prod.swap hj'⟩
    rcases two_sign_kernel e' hp₂ A τ hs hBool h with h | h
    · refine ⟨e'.symm (1, -1), e'.injective ?_, h⟩
      simp [Prod.mul_def]
    · exact atOne h

/-! ### Passage between graphs and matrices -/

-- The two Fourier conventions agree after normalizing the rational adjacency.
private theorem cyclicAdjacency_apply {V : Type*} {N : ℕ}
    (G : SimpleGraph V) (π : ZMod N ≃ V) (i j : ZMod N) :
    letI := Classical.propDecidable (G.Adj (π i) (π j))
    cyclicAdjacency G π i j = if G.Adj (π i) (π j) then 1 else 0 := by
  classical
  rw [cyclicAdjacency, SimpleGraph.adjMatrix_apply]
  rfl

private theorem zero_frequency_nonzero {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℚ)
    (hA : ∀ x y, 0 ≤ A x y) {i j : ZMod N} (h : 0 < A i j) :
    fourierMatrix A 0 0 ≠ 0 := by
  simp only [fourierMatrix, zero_mul, sub_zero, AddChar.map_zero_eq_one, mul_one]
  apply mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  intro hz
  have hz' : (∑ x : ZMod N, ∑ y : ZMod N, A x y) = 0 := by exact_mod_cast hz
  have hpos : 0 < ∑ x : ZMod N, ∑ y : ZMod N, A x y :=
    sum_pos' (fun a _ ↦ sum_nonneg (fun b _ ↦ hA a b))
      ⟨i, mem_univ i, sum_pos' (fun b _ ↦ hA i b) ⟨j, mem_univ j, h⟩⟩
  exact hpos.ne' hz'

open scoped Classical in
private theorem fourierAdjacency_eq_fourierMatrix {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) :
    fourierAdjacency (G.comap π) = fourierMatrix (cyclicAdjacency G π) := by
  have hs : (Real.sqrt N : ℂ) * Real.sqrt N = N := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hs₀ : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  ext i j
  rw [fourierAdjacency, Matrix.mul_apply, fourierMatrix, mul_sum]
  simp_rw [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod N)))]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [transform, Matrix.conjTranspose_apply, Complex.star_def, map_div₀,
    ← AddChar.map_neg_eq_conj, neg_neg, Complex.conj_ofReal, SimpleGraph.adjMatrix_apply,
    cyclicAdjacency_apply, SimpleGraph.comap_adj]
  rw [sub_eq_neg_add, AddChar.map_add_eq_mul]
  split_ifs
  · push_cast
    rw [← hs]
    field_simp
  · simp

open scoped Classical in
private theorem columnSparse_iff_sparseColumns {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) :
    ColumnSparse (fourierAdjacency (G.comap π)) ↔
      SparseColumns (fourierMatrix (cyclicAdjacency G π)) := by
  rw [fourierAdjacency_eq_fourierMatrix]
  rfl

open scoped Classical in
/-- For a fixed cyclic labeling at distinct odd semiprime order, sharpness is
equivalent to a twisted-difference adjacency with a nonempty step set. -/
theorem sharp_iff_twisted_difference {V : Type*} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (G : SimpleGraph V) (π : ZMod (p * q) ≃ V) (hEdge : ∃ x y, G.Adj x y) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    Sharp (G.comap π) ↔
      ∃ (a : (ZMod (p * q))ˣ) (S : Set (ZMod (p * q))),
        a ^ 2 = 1 ∧ S.Nonempty ∧
        (fun z ↦ -(a : ZMod (p * q)) * z) '' S = S ∧
        Disjoint S (Set.range fun x ↦ (1 - (a : ZMod (p * q))) * x) ∧
        ∀ x y, G.Adj (π x) (π y) ↔ y - (a : ZMod (p * q)) * x ∈ S := by
  classical
  let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let A := cyclicAdjacency G π
  have hG : 0 < (G.comap π).edgeFinset.card := by
    rw [Finset.card_pos, SimpleGraph.edgeFinset_nonempty]
    obtain ⟨x, y, hxy⟩ := hEdge
    intro h
    have hadj : (G.comap π).Adj (π.symm x) (π.symm y) := by simpa using hxy
    simp [h] at hadj
  have hsharp : Sharp (G.comap π) ↔ SparseColumns (fourierMatrix A) :=
    (sharp_iff_spectralEquality (G.comap π) hG).trans
      ((edgeEnergy_eq_trace_fourth_iff_columnSparse (G.comap π)).trans
        (columnSparse_iff_sparseColumns G π))
  have hsym : A.IsSymm := SimpleGraph.isSymm_adjMatrix _
  have hdiag (x) : A x x = 0 := by simp [A, cyclicAdjacency_apply]
  have hbool (x y) : A x y = 0 ∨ A x y = 1 := by
    dsimp only [A]
    rw [cyclicAdjacency_apply]
    split_ifs <;> simp
  have hadj (x y) : A x y = 1 ↔ G.Adj (π x) (π y) := by
    dsimp only [A]
    rw [cyclicAdjacency_apply]
    split_ifs <;> simp_all
  dsimp only
  rw [hsharp]
  constructor
  · intro hs
    obtain ⟨u, v, huv⟩ := hEdge
    have huvA : A (π.symm u) (π.symm v) = 1 :=
      (hadj _ _).mpr (by simpa using huv)
    have h00 := zero_frequency_nonzero A
      (fun x y ↦ by rcases hbool x y with h | h <;> simp [h])
      (show 0 < A (π.symm u) (π.symm v) by simp [huvA])
    obtain ⟨a, haa, hk⟩ := sparse_semiprime_kernel hp hq hpo hqo hpq A hsym hdiag hbool h00 hs
    let unit : (ZMod (p * q))ˣ := ⟨a, a, haa, haa⟩
    let S : Set (ZMod (p * q)) := {z | A 0 z = 1}
    have hkernel (x y : ZMod (p * q)) : G.Adj (π x) (π y) ↔ y - a * x ∈ S :=
      (hadj x y).symm.trans (by rw [hk x y]; rfl)
    refine ⟨unit, S, ?_, ⟨π.symm v - a * π.symm u, (hkernel _ _).mp (by simpa using huv)⟩, ?_, ?_, hkernel⟩
    · apply Units.ext
      simpa [unit, pow_two] using haa
    · have hmem (z : ZMod (p * q)) : z ∈ S ↔ -a * z ∈ S := by
        rw [show z ∈ S ↔ G.Adj (π 0) (π z) from (hadj _ _)]
        rw [show - a * z ∈ S ↔ G.Adj (π z) (π 0) by simpa using (hkernel z 0).symm]
        exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact (hmem z).mp hz
      · intro z hz
        refine ⟨-a * z, (hmem z).mp hz, ?_⟩
        change - a * (-a * z) = z
        calc
          -a * (-a * z) = (a * a) * z := by ring
          _ = z := by rw [haa, one_mul]
    · rw [Set.disjoint_left]
      rintro z hz ⟨x, rfl⟩
      have hx : (1 - a) * x = x - a * x := by ring
      change (1 - a) * x ∈ S at hz
      rw [hx] at hz
      exact G.irrefl ((hkernel x x).mpr hz)
  · rintro ⟨a, S, _, _, _, _, h⟩
    have hk (x y : ZMod (p * q)) : A x y = A 0 (y - (a : ZMod (p * q)) * x) := by
      have he : G.Adj (π x) (π y) ↔ G.Adj (π 0) (π (y - (a : ZMod (p * q)) * x)) :=
        (h x y).trans (by simpa using (h 0 (y - (a : ZMod (p * q)) * x)).symm)
      dsimp only [A]
      rw [cyclicAdjacency_apply, cyclicAdjacency_apply]
      simp only [he]
    intro i k j hi hk'
    exact (multiplier_of_kernel A a hk i j hi).trans
      (multiplier_of_kernel A a hk k j hk').symm

end D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime
