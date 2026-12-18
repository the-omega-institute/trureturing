/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoReal
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorTwoReal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If two real embeddings of Q(lam) send lam to different values y1, y2 with y1 > 1 and 3 (y1 - 1)(y2 - 1) >= 2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof applies the frozen ray criterion to the set of field elements whose two images a, b satisfy 0 < a, 0 < b <= 2 y2 / (y2 - 1), b / y2 < a / y1, y1 (1 + a) < y2 (1 + b) and a - b < 3 (y2 - y1) for y1 < y2; consequently the same holds for every algebraic integer lam of degree at least 2 all of whose complex conjugates are real and greater than 1, through the norm of g - 1 and its two largest factors. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. The
frozen criterion `mirrorStep_hits_iff_of_ray` of `MirrorConjugateDisc` gives the trivial list as
soon as some field embedding `σ` of `ℚ⟮lam⟯` and a set `U` containing `1` and `2`, mapped into
itself by `s ↦ (σ lam)⁻¹ * s + 2` and by `s ↦ 2 / (s + 1)`, miss the ray `σ lam * ℚ_{>0}`.

Every frozen application uses a set cut out by one conjugate. A single real conjugate above `1`
cannot give a criterion, since `lam` itself may be that conjugate and `lam = 2 + √2` has a start
off the trivial list. `mirrorStep_hits_iff_of_two_real` uses two real conjugates jointly: for
`1 < y₁ < y₂`, `y_i = σ_i lam`, and `3 (y₁ - 1) (y₂ - 1) ≥ 2`, the set `U ⊆ ℚ⟮lam⟯` of elements
`s` with `a = σ₁ s`, `b = σ₂ s` satisfying

* `0 < a`, `0 < b ≤ 2 y₂ / (y₂ - 1)`,
* `b / y₂ < a / y₁` (P1), `y₁ (1 + a) < y₂ (1 + b)` (P2), `a - b < 3 (y₂ - y₁)` (P3),

contains `1` and `2`, is stable under both maps, and misses the ray, where P1 reads `x < x`. The
step `s ↦ s / y + 2` turns P3 into P2 and uses `3 (y₁ - 1) (y₂ - 1) ≥ 2` once, through
`2 y₂ / (y₂ - 1) ≤ 3 y₂ (y₁ - 1)`; the step `s ↦ 2 / (s + 1)` turns P2 into P1.

`mirrorStep_hits_iff_of_totally_real` applies it to algebraic integers of degree at least `2`
whose complex conjugates are all real and greater than `1`: the norm of `g - 1` is a positive
integer and the product of the numbers `σ g - 1`, so the two largest factors have product at
least `1`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal

open IntermediateField Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers

/-! ### The joint invariant of two real conjugates -/

/-- The invariant on the two images `a = σ₁ s`, `b = σ₂ s` for `y₁ = σ₁ lam`, `y₂ = σ₂ lam`. -/
private def Inv (y₁ y₂ a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ b ≤ 2 * y₂ / (y₂ - 1) ∧ b * y₁ < a * y₂ ∧ y₁ * (1 + a) < y₂ * (1 + b) ∧
    a - b < 3 * (y₂ - y₁)

/-- The points `(c, c)` with `0 < c ≤ 2`, in particular `1` and `2`, satisfy the invariant. -/
private theorem inv_const {y₁ y₂ c : ℝ} (h1 : 1 < y₁) (h12 : y₁ < y₂) (hc0 : 0 < c)
    (hc : c ≤ 2) : Inv y₁ y₂ c c := by
  have hy : 0 < y₂ - 1 := by linarith
  refine ⟨hc0, hc0, ?_, by nlinarith, by nlinarith, by linarith⟩
  rw [le_div_iff₀ hy]; nlinarith

/-- The step `s ↦ s / y + 2` preserves the invariant; this is where `3 (y₁ - 1) (y₂ - 1) ≥ 2`
enters. -/
private theorem inv_h {y₁ y₂ a b : ℝ} (h1 : 1 < y₁) (h12 : y₁ < y₂)
    (hH : 2 ≤ 3 * (y₁ - 1) * (y₂ - 1)) (h : Inv y₁ y₂ a b) :
    Inv y₁ y₂ (y₁⁻¹ * a + 2) (y₂⁻¹ * b + 2) := by
  obtain ⟨ha, hb, hF, hP1, hP2, hP3⟩ := h
  have hy1 : 0 < y₁ := by linarith
  have hy2 : 0 < y₂ := by linarith
  have hy2' : 0 < y₂ - 1 := by linarith
  rw [le_div_iff₀ hy2'] at hF
  obtain ⟨u, rfl⟩ : ∃ u, a = u * y₁ := ⟨a / y₁, by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v * y₂ := ⟨b / y₂, by field_simp⟩
  have e1 : y₁⁻¹ * (u * y₁) = u := by field_simp
  have e2 : y₂⁻¹ * (v * y₂) = v := by field_simp
  rw [e1, e2]
  have hu0 : 0 < u := by nlinarith
  have hv0 : 0 < v := by nlinarith
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hy2']; nlinarith
  · have : v * y₁ < u * y₁ := by nlinarith
    nlinarith
  · nlinarith
  · have hv2 : v * (y₂ - 1) ≤ 2 := by nlinarith
    have key : (u - v) * y₁ < 3 * (y₂ - y₁) + v * (y₂ - y₁) := by nlinarith
    have hb3 : v * y₂ + 3 * y₂ ≤ 3 * y₁ * y₂ := by nlinarith
    have hD : 0 < y₂ - y₁ := by linarith
    nlinarith [mul_pos hD hy1, mul_pos hD hy2]

/-- The step `s ↦ 2 / (s + 1)` preserves the invariant. -/
private theorem inv_c {y₁ y₂ a b : ℝ} (h1 : 1 < y₁) (h12 : y₁ < y₂) (h : Inv y₁ y₂ a b) :
    Inv y₁ y₂ (2 / (a + 1)) (2 / (b + 1)) := by
  obtain ⟨ha, hb, hF, hP1, hP2, hP3⟩ := h
  have hy1 : 0 < y₁ := by linarith
  have hy2' : 0 < y₂ - 1 := by linarith
  have hD : 0 < y₂ - y₁ := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hy2', div_mul_eq_mul_div, div_le_iff₀ hb1]; nlinarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hb1 ha1]; nlinarith
  · have e1 : y₁ * (1 + 2 / (a + 1)) = y₁ * (a + 3) / (a + 1) := by field_simp; ring
    have e2 : y₂ * (1 + 2 / (b + 1)) = y₂ * (b + 3) / (b + 1) := by field_simp; ring
    rw [e1, e2, div_lt_div_iff₀ ha1 hb1]
    nlinarith [mul_pos hD (mul_pos ha1 hb1)]
  · rw [div_sub_div _ _ ha1.ne' hb1.ne', div_lt_iff₀ (mul_pos ha1 hb1)]
    have : (b - a) * y₁ < a * (y₂ - y₁) := by nlinarith
    have : (b - a) < a * (y₂ - y₁) := by nlinarith [mul_pos ha hD]
    nlinarith [mul_pos ha hD, mul_pos hb hD, mul_pos (mul_pos ha hb) hD]

/-- The ray misses the invariant: on `(y₁ x, y₂ x)` the relation P1 reads `x < x`. -/
private theorem not_inv_ray {y₁ y₂ x : ℝ} : ¬ Inv y₁ y₂ (y₁ * x) (y₂ * x) := by
  rintro ⟨-, -, -, h, -⟩; nlinarith

/-- The criterion for ordered conjugates `1 < y₁ < y₂`. -/
private theorem two_real_core {lam : ℝ} (σ₁ σ₂ : ℚ⟮lam⟯ →+* ℝ)
    (h1 : 1 < σ₁ (AdjoinSimple.gen ℚ lam))
    (h12 : σ₁ (AdjoinSimple.gen ℚ lam) < σ₂ (AdjoinSimple.gen ℚ lam))
    (hH : 2 ≤ 3 * (σ₁ (AdjoinSimple.gen ℚ lam) - 1) * (σ₂ (AdjoinSimple.gen ℚ lam) - 1)) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  set g := AdjoinSimple.gen ℚ lam
  refine mirrorStep_hits_iff_of_ray (RingHom.id _)
    (U := {s | Inv (σ₁ g) (σ₂ g) (σ₁ s) (σ₂ s)}) ?_ ?_ ?_ ?_ ?_ q
  · simp only [Set.mem_ofPred_eq, map_one]
    exact inv_const h1 h12 one_pos one_le_two
  · simp only [Set.mem_ofPred_eq, map_ofNat]
    exact inv_const h1 h12 two_pos le_rfl
  · intro s hs
    simp only [Set.mem_ofPred_eq, RingHom.id_apply, map_add, map_mul, map_inv₀, map_ofNat] at hs ⊢
    exact inv_h h1 h12 hH hs
  · intro s hs
    simp only [Set.mem_ofPred_eq, map_div₀, map_add, map_one, map_ofNat] at hs ⊢
    exact inv_c h1 h12 hs
  · intro x _ hx
    simp only [Set.mem_ofPred_eq, RingHom.id_apply, map_mul, map_ratCast] at hx
    exact not_inv_ray hx

/-- **Two real conjugates.** If two real embeddings `σ₁, σ₂` of `ℚ⟮lam⟯` send `lam` to different
values `y₁ = σ₁ lam > 1` and `y₂ = σ₂ lam` with `3 (y₁ - 1) (y₂ - 1) ≥ 2`, the rational starts
reaching `1` or `2` under `mirrorStep lam` are exactly `q = 1` and the solutions of
`4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_two_real {lam : ℝ} (σ₁ σ₂ : ℚ⟮lam⟯ →+* ℝ)
    (h1 : 1 < σ₁ (AdjoinSimple.gen ℚ lam))
    (hne : σ₁ (AdjoinSimple.gen ℚ lam) ≠ σ₂ (AdjoinSimple.gen ℚ lam))
    (hH : 2 ≤ 3 * (σ₁ (AdjoinSimple.gen ℚ lam) - 1) * (σ₂ (AdjoinSimple.gen ℚ lam) - 1)) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  have h2 : 1 < σ₂ (AdjoinSimple.gen ℚ lam) := by
    by_contra h
    have h' : σ₂ (AdjoinSimple.gen ℚ lam) - 1 ≤ 0 := by linarith
    have h1' : 0 < σ₁ (AdjoinSimple.gen ℚ lam) - 1 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1'.le h']
  rcases lt_or_gt_of_ne hne with h | h
  · exact two_real_core σ₁ σ₂ h1 h hH q
  · exact two_real_core σ₂ σ₁ h2 h (by linarith) q

/-! ### Totally real algebraic integers -/

/-- Positive reals on a finite type with at least two elements and product at least `1`: two
distinct indices have product at least `1`. -/
private theorem exists_pair_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hcard : 2 ≤ Fintype.card ι) (hprod : 1 ≤ ∏ i, p i) :
    ∃ a b, a ≠ b ∧ 1 ≤ p a * p b := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]; omega
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ p hne
  have hcard' : (Finset.univ.erase a).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hne' : (Finset.univ.erase a).Nonempty := by
    rw [← Finset.card_pos, hcard']; omega
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (Finset.univ.erase a) p hne'
  refine ⟨a, b, (Finset.ne_of_mem_erase hb).symm, ?_⟩
  have h1 : ∏ i, p i = p a * ∏ i ∈ Finset.univ.erase a, p i :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ a)).symm
  have h2 : ∏ i ∈ Finset.univ.erase a, p i ≤ p b ^ (Finset.univ.erase a).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => (hp i).le) hbmax
  have hab : p b ≤ p a := ha b (Finset.mem_univ _)
  have hpa := hp a
  have hpb := hp b
  rcases le_or_gt 1 (p b) with h | h
  · nlinarith
  · have h3 : p b ^ (Finset.univ.erase a).card ≤ p b :=
      pow_le_of_le_one hpb.le h.le (by rw [hcard']; omega)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hpa.le
    linarith

/-- **Totally real algebraic integers.** If `lam` is an algebraic integer of degree at least `2`
and every embedding of `ℚ⟮lam⟯` into `ℂ` sends `lam` to a real number greater than `1`, the
rational starts reaching `1` or `2` under `mirrorStep lam` are exactly `q = 1` and the solutions
of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_totally_real {lam : ℝ} (hint : IsIntegral ℤ lam)
    (hdeg : 2 ≤ (minpoly ℚ lam).natDegree)
    (hreal : ∀ σ : ℚ⟮lam⟯ →+* ℂ,
      (σ (AdjoinSimple.gen ℚ lam)).im = 0 ∧ 1 < (σ (AdjoinSimple.gen ℚ lam)).re) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  classical
  set K := ℚ⟮lam⟯
  set g : K := AdjoinSimple.gen ℚ lam
  set P := minpoly ℤ lam
  have hintQ : IsIntegral ℚ lam := hint.tower_top
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hintQ
  have hr : ∀ σ : K →ₐ[ℚ] ℂ, (σ g).im = 0 ∧ 1 < (σ g).re := fun σ => hreal σ.toRingHom
  -- `g` is integral over `ℤ` and a root of `P`
  let ι : K →+* ℝ := (IntermediateField.val K : K →ₐ[ℚ] ℝ)
  have hιg : ι.toIntAlgHom g = lam := AdjoinSimple.coe_gen ℚ lam
  have hgint : IsIntegral ℤ g :=
    (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).1 (by rw [hιg]; exact hint)
  have hPg : aeval g P = 0 := by
    apply ι.toIntAlgHom.toRingHom.injective
    change ι.toIntAlgHom (aeval g P) = ι.toIntAlgHom 0
    rw [← aeval_algHom_apply, hιg, map_zero]
    exact minpoly.aeval ℤ lam
  -- the norm of `g - 1` is an integer
  have hNint : IsIntegral ℤ (Algebra.norm ℚ (g - 1)) :=
    Algebra.isIntegral_norm ℚ (hgint.sub isIntegral_one)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hNint
  -- and it is the product of the positive reals `p σ`
  let p : (K →ₐ[ℚ] ℂ) → ℝ := fun σ => (σ g).re - 1
  have hp : ∀ σ, 0 < p σ := fun σ => by simp only [p]; linarith [(hr σ).2]
  have hfac : ∀ σ : K →ₐ[ℚ] ℂ, σ (g - 1) = ((p σ : ℝ) : ℂ) := by
    intro σ
    apply Complex.ext <;> simp [p, (hr σ).1]
  have hnorm := Algebra.norm_eq_prod_embeddings (K := ℚ) (E := ℂ) (g - 1)
  rw [← hn, Finset.prod_congr rfl (fun σ _ => hfac σ), ← Complex.ofReal_prod] at hnorm
  have hnR : ((n : ℝ) : ℂ) = ((∏ σ, p σ : ℝ) : ℂ) := by
    rw [← hnorm]; simp
  have hnR' : (n : ℝ) = ∏ σ, p σ := Complex.ofReal_injective hnR
  have hprodpos : 0 < ∏ σ, p σ := Finset.prod_pos (fun σ _ => hp σ)
  have hn1 : 1 ≤ ∏ σ, p σ := by
    rw [← hnR'] at hprodpos ⊢
    have : (0 : ℤ) < n := by exact_mod_cast hprodpos
    exact_mod_cast this
  -- there are at least two embeddings
  have hcard : 2 ≤ Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ K ℂ, adjoin.finrank hintQ]; exact hdeg
  obtain ⟨a, b, hab, hpab⟩ := exists_pair_one_le p hp hcard hn1
  -- distinct embeddings take distinct values at `g`
  have hval : a g ≠ b g := by
    intro h
    apply hab
    exact adjoin_algHom_ext ℚ (by rintro x rfl; exact h)
  -- the real parts are real roots of `P`
  have hroot : ∀ σ : K →ₐ[ℚ] ℂ, aeval (σ g).re P = 0 := by
    intro σ
    have hσ : ((σ g).re : ℂ) = σ g := Complex.ext (by simp) (by simp [(hr σ).1])
    have h1 : aeval (σ g) P = 0 := by
      have := aeval_algHom_apply (σ : K →+* ℂ).toIntAlgHom g P
      rw [hPg, map_zero] at this
      exact this
    have h2 := aeval_algHom_apply (Complex.ofRealHom.toIntAlgHom) (σ g).re P
    change aeval ((σ g).re : ℂ) P = ((aeval (σ g).re P : ℝ) : ℂ) at h2
    rw [hσ, h1] at h2
    exact_mod_cast h2.symm
  obtain ⟨τa, hτa⟩ := exists_emb hint _ (hroot a)
  obtain ⟨τb, hτb⟩ := exists_emb hint _ (hroot b)
  refine mirrorStep_hits_iff_of_two_real τa τb ?_ ?_ ?_ q
  · rw [hτa]; exact (hr a).2
  · rw [hτa, hτb]
    intro h
    exact hval (Complex.ext h (by rw [(hr a).1, (hr b).1]))
  · rw [hτa, hτb]
    simp only [p] at hpab
    nlinarith

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
