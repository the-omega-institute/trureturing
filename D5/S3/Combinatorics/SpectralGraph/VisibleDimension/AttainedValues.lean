/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On 2^r m points, m odd, the visible dimension takes every value up to 2^(r-1) (m+1). -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

/-!
# The visible dimensions of matrices with a transitive symmetry

Let `m` be odd.  On the group `F_2^r × ℤ/m` consider the weight with the values `3, 6, 12, …` on the
unit vectors of `F_2^r` and, for `m ≥ 3`, the value `1` on the two generators `±1` of `ℤ/m`.  Its
Fourier transform is the sum of a signed sum of the numbers `3 · 2^i` and a term `2 cos(2πj/m)`. The
signed sums are integers, two of them that differ have distance at least `6`, and the cosine term
lies between `-2` and `2`.  So the transform separates all pairs `(ξ, {j, -j})`.  These are
`2^r (m + 1) / 2` pairs, which is the upper bound for the visible dimension of a matrix with a
transitive symmetry on `2^r m` points.

A polynomial in this matrix has any smaller positive number of eigenvalues, so all values up to the
bound occur.
-/

set_option autoImplicit false

open Module Finset

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues

open SpectralDecomposition IrreducibleLength SignCharacters TranslationMatrices

open private finite_spectrum from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open private exists_card_spectrum_eq from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

open private translationMatrix_isSymm translationMatrix_inv spectrum_translationMatrix
  visibleDim_translationMatrix zmod2_cases val_one2 finite_dual card_dual_eq signAddChar from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

/-- The numbers `±1, ±2, ±4, …` satisfy no nontrivial relation with coefficients in `{-1,0,1}`. -/
private theorem binary_relation_trivial (r : ℕ) : ∀ (e : Fin r → ℤ) (c : Fin r → ℝ),
    (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) → (∀ i, |c i| = 2 ^ (i : ℕ)) → ∑ i, e i * c i = 0 →
    e = 0 := by
  induction r with
  | zero => intro e _ _ _ _; exact funext fun i => i.elim0
  | succ r ih =>
    intro e c he hc hs
    rw [Fin.sum_univ_castSucc] at hs
    have h1 : |∑ i : Fin r, (e i.castSucc : ℝ) * c i.castSucc| ≤ 2 ^ r - 1 := by
      calc _ ≤ ∑ i : Fin r, |(e i.castSucc : ℝ) * c i.castSucc| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin r, (2 : ℝ) ^ (i : ℕ) := by
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul, hc]
            rcases he i.castSucc with h | h | h <;> rw [h] <;> simp
        _ = 2 ^ r - 1 := by
            rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) r, geom_sum_eq (by norm_num)]
            norm_num
    have h2 : e (Fin.last r) = 0 := by
      by_contra hne
      have h3 : |(e (Fin.last r) : ℝ) * c (Fin.last r)| = 2 ^ r := by
        rw [abs_mul, hc]
        rcases he (Fin.last r) with h | h | h
        · rw [h]; simp
        · exact absurd h hne
        · rw [h]; simp
      have h4 : (e (Fin.last r) : ℝ) * c (Fin.last r)
          = -∑ i : Fin r, (e i.castSucc : ℝ) * c i.castSucc := by linarith
      rw [h4, abs_neg] at h3
      linarith
    have h5 := ih (fun i => e i.castSucc) (fun i => c i.castSucc) (fun i => he _)
      (fun i => by rw [hc]; rfl) (by rw [h2] at hs; simpa using hs)
    funext i
    refine Fin.lastCases h2 (fun i => ?_) i
    exact congrFun h5 i

/-- The weight `w` on `F_2^r × ℤ/m` with `w(e_i, 0) = 3·2^i` for `i = 0, …, r-1`,
`w(0, 1) = w(0, -1) = 1` if `m ≥ 3`, and `w = 0` elsewhere. -/
noncomputable def extremalWeight (r m : ℕ) : (Fin r → ZMod 2) × ZMod m → ℝ := fun z =>
  (∑ i, if z = (Pi.single i 1, 0) then 3 * 2 ^ (i : ℕ) else 0) +
    if 3 ≤ m ∧ (z = (0, 1) ∨ z = (0, -1)) then 1 else 0

/-- The values of `extremalWeight`. -/
private theorem extremalWeight_spec (r m : ℕ) :
    (∀ i : Fin r, extremalWeight r m (Pi.single i 1, 0) = 3 * 2 ^ (i : ℕ)) ∧
    (3 ≤ m → extremalWeight r m (0, 1) = 1 ∧ extremalWeight r m (0, -1) = 1) ∧
    ∀ z, (∀ i : Fin r, z ≠ (Pi.single i 1, 0)) → (3 ≤ m → z ≠ (0, 1) ∧ z ≠ (0, -1)) →
      extremalWeight r m z = 0 := by
  have h10 : ∀ i : Fin r, (Pi.single i 1 : Fin r → ZMod 2) ≠ 0 := by
    intro i h; have := congrFun h i; simp at this
  refine ⟨fun i => ?_, fun hm => ⟨?_, ?_⟩, fun z h1 h2 => ?_⟩
  · rw [extremalWeight, sum_eq_single i, ite_eq_left rfl, ite_eq_right, add_zero]
    · rintro ⟨-, h | h⟩ <;> exact h10 i (congrArg Prod.fst h)
    · intro j _ hj
      rw [ite_eq_right]
      intro h
      have := congrFun (congrArg Prod.fst h) i
      simp [hj.symm] at this
    · intro h; exact absurd (mem_univ i) h
  · rw [extremalWeight, sum_eq_zero, ite_eq_left ⟨hm, Or.inl rfl⟩, zero_add]
    intro i _
    rw [ite_eq_right fun h => h10 i (congrArg Prod.fst h).symm]
  · rw [extremalWeight, sum_eq_zero, ite_eq_left ⟨hm, Or.inr rfl⟩, zero_add]
    intro i _
    rw [ite_eq_right fun h => h10 i (congrArg Prod.fst h).symm]
  · rw [extremalWeight, sum_eq_zero fun i _ => ite_eq_right (h1 i), ite_eq_right, add_zero]
    rintro ⟨hm, h | h⟩
    · exact (h2 hm).1 h
    · exact (h2 hm).2 h

private theorem neg_eq_self_F2 {r : ℕ} (a : Fin r → ZMod 2) : -a = a := ZModModule.neg_eq_self a

private theorem extremalWeight_neg (r m : ℕ) (z : (Fin r → ZMod 2) × ZMod m) :
    extremalWeight r m (-z) = extremalWeight r m z := by
  have h : ∀ y : (Fin r → ZMod 2) × ZMod m, -z = y ↔ z = -y := fun y => neg_eq_iff_eq_neg
  simp only [extremalWeight, h, Prod.neg_mk, neg_zero, neg_eq_self_F2, neg_neg]
  congr 2
  rw [or_comm]

/-- The character `(a, b) ↦ (-1)^{ξ·a} e^{2πi jb/m}` of `F_2^r × ℤ/m`. -/
private noncomputable def pairChar {r m : ℕ} [NeZero m] (ξ : Dual (ZMod 2) (Fin r → ZMod 2))
    (j : ZMod m) : AddChar ((Fin r → ZMod 2) × ZMod m) ℂ :=
  (signAddChar ξ).compAddMonoidHom (AddMonoidHom.fst _ _) *
    (ZMod.stdAddChar.mulShift j).compAddMonoidHom (AddMonoidHom.snd _ _)

private theorem pairChar_apply {r m : ℕ} [NeZero m] (ξ : Dual (ZMod 2) (Fin r → ZMod 2))
    (j : ZMod m)
    (z : (Fin r → ZMod 2) × ZMod m) :
    pairChar ξ j z = (-1) ^ (ξ z.1).val * ZMod.stdAddChar (j * z.2) := rfl

private theorem fourierR_extremalWeight {r m : ℕ} [NeZero m] (ξ : Dual (ZMod 2) (Fin r → ZMod 2))
    (j : ℕ) : fourierR (extremalWeight r m) (pairChar ξ (j : ZMod m))
      = (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (ξ (Pi.single i 1)).val) +
        if 3 ≤ m then 2 * Real.cos (2 * Real.pi * j / m) else 0 := by
  have h1 : ∑ z, (extremalWeight r m z : ℂ) * pairChar ξ (j : ZMod m) z
      = (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℂ) ^ (ξ (Pi.single i 1)).val) +
        if 3 ≤ m then pairChar ξ (j : ZMod m) (0, 1) + pairChar ξ (j : ZMod m) (0, -1) else 0 := by
    simp only [extremalWeight, Complex.ofReal_add, Complex.ofReal_sum, add_mul, sum_add_distrib]
    congr 1
    · simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (Pi.single i 1, 0)]
      · rw [ite_eq_left rfl, pairChar_apply]; simp
      · intro z _ hz; rw [ite_eq_right hz]; simp
      · intro h; exact absurd (mem_univ _) h
    · split_ifs with hm
      · have hne : ((0, 1) : (Fin r → ZMod 2) × ZMod m) ≠ (0, -1) := by
          intro h
          have h2 : (1 : ZMod m) = -1 := congrArg Prod.snd h
          have h3 : ((2 : ℕ) : ZMod m) = 0 := by
            push_cast; rw [← one_add_one_eq_two]; nth_rewrite 2 [h2]; simp
          have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 m).1 h3)
          omega
        rw [← sum_subset (subset_univ {(0, 1), (0, -1)}), sum_pair hne]
        · simp [hm]
        · intro z _ hz
          simp only [mem_insert, mem_singleton] at hz
          simp [hz]
      · simp [hm]
  rw [fourierR, h1]
  have h2 : ∀ s : ZMod m, pairChar ξ (j : ZMod m) (0, s) = ZMod.stdAddChar ((j : ZMod m) * s) := by
    intro s; rw [pairChar_apply]; simp
  have h3 : (pairChar ξ (j : ZMod m) (0, 1) + pairChar ξ (j : ZMod m) (0, -1)).re
      = 2 * Real.cos (2 * Real.pi * j / m) := by
    rw [h2, h2, mul_one, mul_neg, mul_one, AddChar.map_neg_eq_conj, Complex.add_re,
      Complex.conj_re]
    have h4 : (ZMod.stdAddChar (j : ZMod m) : ℂ) = Complex.exp
        (2 * Real.pi * Complex.I * j / m) := by
      have := ZMod.stdAddChar_coe (N := m) (j : ℤ)
      push_cast at this
      exact this
    have h5 : (2 * Real.pi * Complex.I * j / m : ℂ) = ((2 * Real.pi * j / m : ℝ)
        : ℂ) * Complex.I := by
      push_cast; ring
    rw [h4, h5, Complex.exp_ofReal_mul_I_re]; ring
  rw [Complex.add_re]
  congr 1
  · have : (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℂ) ^ (ξ (Pi.single i 1)).val)
        = ((∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (ξ (Pi.single i 1)).val : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  · split_ifs
    · exact h3
    · simp

private theorem visibleDim_extremalWeight (r : ℕ) {m : ℕ} [NeZero m] (hm : Odd m)
    (x : (Fin r → ZMod 2) × ZMod m) :
    2 * visibleDim (translationMatrix (extremalWeight r m)) x = 2 ^ r * (m + 1) := by
  have hsymm := translationMatrix_isSymm (extremalWeight_neg r m)
  have hcard : Fintype.card ((Fin r → ZMod 2) × ZMod m) = 2 ^ r * m := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  apply le_antisymm
  · obtain ⟨-, -, -, -, -, -, h⟩ := visibleDim_bound
      (G := Multiplicative ((Fin r → ZMod 2) × ZMod m)) hsymm
      (fun g x y => translationMatrix_inv _ g.toAdd x y) hm hcard x
    exact h
  · obtain ⟨n, hn⟩ := hm
    have := finite_dual (V := Fin r → ZMod 2)
    have : Fintype (Dual (ZMod 2) (Fin r → ZMod 2)) := Fintype.ofFinite _
    rw [visibleDim_translationMatrix (extremalWeight_neg r m)]
    let f : Dual (ZMod 2) (Fin r → ZMod 2) × Fin (n + 1) → ℝ := fun p =>
      fourierR (extremalWeight r m) (pairChar p.1 ((p.2 : ℕ) : ZMod m))
    have hf : Function.Injective f := by
      rintro ⟨ξ, i⟩ ⟨η, j⟩ h
      simp only [f, fourierR_extremalWeight] at h
      set c : ℕ → ℝ := fun j => if 3 ≤ m then 2 * Real.cos (2 * Real.pi * j / m) else 0 with hc
      have hcb : ∀ j, |c j| ≤ 2 := by
        intro j; simp only [hc]; split_ifs
        · rw [abs_mul]; have := Real.abs_cos_le_one (2 * Real.pi * j / m); norm_num; exact this
        · simp
      have h : (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (ξ (Pi.single i 1)).val) + c i
        = (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (η (Pi.single i 1)).val) + c j := h
      let z : ZMod 2 → ℤ := fun a => if a = 0 then 0 else 1
      let e : Fin r → ℤ := fun i => z (ξ (Pi.single i 1)) - z (η (Pi.single i 1))
      have he : ∀ i, (e i = -1 ∨ e i = 0 ∨ e i = 1) := by
        intro i
        rcases zmod2_cases (ξ (Pi.single i 1)) with a | a <;>
          rcases zmod2_cases (η (Pi.single i 1)) with c | c <;> simp [e, z, a, c]
      have hd : c j - c i = -6 * ((∑ i, e i * 2 ^ (i : ℕ) : ℤ) : ℝ) := by
        have : (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (ξ (Pi.single i 1)).val) -
            (∑ i : Fin r, 3 * 2 ^ (i : ℕ) * (-1 : ℝ) ^ (η (Pi.single i 1)).val)
            = -6 * ((∑ i, e i * 2 ^ (i : ℕ) : ℤ) : ℝ) := by
          push_cast
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rcases zmod2_cases (ξ (Pi.single i 1)) with a | a <;>
            rcases zmod2_cases (η (Pi.single i 1)) with c | c <;>
            simp [e, z, a, c, val_one2] <;> ring
        linarith
      have hzero : (∑ i, e i * 2 ^ (i : ℕ) : ℤ) = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((∑ i, e i * 2 ^ (i : ℕ) : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne
        have h2 : |c j - c i| ≤ 4 := (abs_sub _ _).trans (by linarith [hcb i, hcb j])
        rw [hd, abs_mul, show |(-6 : ℝ)| = 6 by norm_num] at h2
        linarith
      have he0 := binary_relation_trivial r e (fun i => 2 ^ (i : ℕ)) he
        (fun i => abs_of_pos (by positivity)) (by exact_mod_cast hzero)
      have hξη : ξ = η := by
        refine (Pi.basisFun (ZMod 2) (Fin r)).ext fun i => ?_
        have h1 := congrFun he0 i
        rw [Pi.basisFun_apply]
        rcases zmod2_cases (ξ (Pi.single i 1)) with a | a <;>
          rcases zmod2_cases (η (Pi.single i 1)) with c | c <;> simp [e, z, a, c] at h1 ⊢
      have hcc : c i = c j := by rw [hzero] at hd; simp at hd; linarith
      have hij : i = j := by
        by_cases h3 : 3 ≤ m
        · simp only [hc, h3, ite_true] at hcc
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have hang : ∀ i : Fin (n + 1), 2 * Real.pi * ((i : ℕ) : ℝ) / m ∈ Set.Icc 0 Real.pi := by
            intro i
            have h4 : 2 * ((i : ℕ) : ℝ) ≤ m := by
              have := i.2; exact_mod_cast (by omega : 2 * (i : ℕ) ≤ m)
            have := Real.pi_pos
            constructor
            · positivity
            · rw [div_le_iff₀ hmpos]; nlinarith
          have h5 := Real.injOn_cos (hang i) (hang j) (by linarith)
          have h6 : ((i : ℕ) : ℝ) = (j : ℕ) := by
            have := Real.pi_pos
            field_simp at h5
            linarith
          exact Fin.ext (by exact_mod_cast h6)
        · exact Fin.ext (by omega)
      rw [hξη, hij]
    have h1 : (Set.range f).ncard = 2 ^ r * (n + 1) := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        card_dual_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have h2 : (Set.range f).ncard ≤ (Set.range (fourierR (extremalWeight r m))).ncard := by
      refine Set.ncard_le_ncard ?_ ?_
      · rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
      · rw [← spectrum_translationMatrix (extremalWeight_neg r m)]; exact finite_spectrum _
    rw [h1] at h2
    calc 2 ^ r * (m + 1) = 2 * (2 ^ r * (n + 1)) := by rw [hn]; ring
      _ ≤ _ := Nat.mul_le_mul_left 2 h2

/-- **The bound is attained for every order `2^r m`, `m` odd.**  The weight `w` on `F_2^r × ℤ/m`
with `w(e_i, 0) = 3 · 2^i` for `i = 0, …, r - 1`, `w(0, 1) = w(0, -1) = 1` if `m ≥ 3`, and `w = 0`
elsewhere gives a matrix `K(x,y) = w(y - x)` with visible dimension `2^r (m + 1) / 2`. -/
theorem extremalWeight_attains (r : ℕ) {m : ℕ} [NeZero m] (hm : Odd m) :
    ((∀ i : Fin r, extremalWeight r m (Pi.single i 1, 0) = 3 * 2 ^ (i : ℕ)) ∧
      (3 ≤ m → extremalWeight r m (0, 1) = 1 ∧ extremalWeight r m (0, -1) = 1) ∧
      ∀ z, (∀ i : Fin r, z ≠ (Pi.single i 1, 0)) → (3 ≤ m → z ≠ (0, 1) ∧ z ≠ (0, -1)) →
        extremalWeight r m z = 0) ∧
    ∀ x, 2 * visibleDim (translationMatrix (extremalWeight r m)) x = 2 ^ r * (m + 1) :=
  ⟨extremalWeight_spec r m, visibleDim_extremalWeight r hm⟩

/-- **The exact range.**  Let `m` be odd.  A number `v` is the visible dimension of all vertices for
some real symmetric matrix on `F_2^r × ℤ/m` that is invariant under translations if and only if
`1 ≤ v` and `2 v ≤ 2^r (m + 1)`. -/
theorem exists_visibleDim_eq_iff (r : ℕ) {m : ℕ} [NeZero m] (hm : Odd m) (v : ℕ) :
    (∃ K : Matrix ((Fin r → ZMod 2) × ZMod m) ((Fin r → ZMod 2) × ZMod m) ℝ, K.IsSymm ∧
      (∀ g x y, K (g + x) (g + y) = K x y) ∧ ∀ x, visibleDim K x = v) ↔
    1 ≤ v ∧ 2 * v ≤ 2 ^ r * (m + 1) := by
  have hcard : Fintype.card ((Fin r → ZMod 2) × ZMod m) = 2 ^ r * m := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  constructor
  · rintro ⟨K, hK, hinv, h⟩
    have hG : ∀ (g : Multiplicative ((Fin r → ZMod 2) × ZMod m)) x y,
        K (g • x) (g • y) = K x y := fun g x y => hinv g.toAdd x y
    have h1 : visibleDim K 0 ∈ Set.Icc 1 (irrLength (Multiplicative ((Fin r → ZMod 2) × ZMod m))
        ((Fin r → ZMod 2) × ZMod m)) := by
      rw [← range_visibleDim (0 : (Fin r → ZMod 2) × ZMod m)]
      exact ⟨K, hK, hG, rfl⟩
    obtain ⟨-, -, -, -, -, -, h2⟩ := visibleDim_bound hK hG hm hcard 0
    rw [h 0] at h1 h2
    exact ⟨h1.1, h2⟩
  · rintro ⟨hv, hv'⟩
    have hsymm := translationMatrix_isSymm (extremalWeight_neg r m)
    have h1 := visibleDim_extremalWeight r hm 0
    rw [visibleDim_eq_card_spectrum (G := Multiplicative ((Fin r → ZMod 2) × ZMod m)) hsymm
      (fun g x y => translationMatrix_inv _ g.toAdd x y)] at h1
    obtain ⟨K, hK, hA, hc⟩ := exists_card_spectrum_eq hsymm hv (by omega : v ≤ _)
    have hinv : ∀ g x y, K (g + x) (g + y) = K x y := fun g x y =>
      hA (show Equiv.addLeft g ∈ autGroup _ from fun x y => translationMatrix_inv _ g x y) x y
    exact ⟨K, hK, hinv, fun x => by
      rw [visibleDim_eq_card_spectrum (G := Multiplicative ((Fin r → ZMod 2) × ZMod m)) hK
        (fun g x y => hinv g.toAdd x y), hc]⟩

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
