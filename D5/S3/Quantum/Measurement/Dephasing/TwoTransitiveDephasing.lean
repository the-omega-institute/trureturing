/- GID: D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Covariant dephasing has one parameter per orbital and is uniform exactly for 2-transitive relabellings. -/
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-! # Dephasing maps that commute with a group of relabellings

A completely positive map on complex matrices that fixes every basis projector multiplies
each entry of its input by the matching entry of a positive semidefinite matrix with unit
diagonal. Commuting with the relabellings of a permutation group makes that matrix constant
on the orbits of ordered pairs of distinct labels. Hermitian matrices of this kind are
encoded by one real number per orbit, the sum of the real and imaginary parts of the entry.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing

open Matrix
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open scoped ComplexOrder

variable {N : ℕ}

/-- The permutation matrix sending the basis vector at `x` to the basis vector at `g x`.
It equals `(g⁻¹).permMatrix ℂ`. -/
def relabelling (g : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun y x => if y = g x then 1 else 0

/-- Completely positive maps that fix every basis projector and commute with
conjugation by the relabelling matrix of every element of `G`. -/
def covariantDephasing (G : Subgroup (Equiv.Perm (Fin N))) :
    Set (MatrixMap (Fin N) (Fin N) ℂ) :=
  {Φ | Φ.IsCompletelyPositive ∧
    (∀ x, Φ (Matrix.single x x 1) = Matrix.single x x 1) ∧
    ∀ g ∈ G, ∀ ρ, Φ (relabelling g * ρ * (relabelling g)ᴴ) =
      relabelling g * Φ ρ * (relabelling g)ᴴ}

/-- Uniform dephasing: `ρ ↦ c ρ + (1 - c) diag ρ`. -/
def uniformDephasing (c : ℝ) : MatrixMap (Fin N) (Fin N) ℂ where
  toFun ρ := (c : ℂ) • ρ + (1 - (c : ℂ)) • Matrix.diagonal ρ.diag
  map_add' ρ σ := by
    ext x y
    by_cases h : x = y
    · simp [h, Matrix.diagonal]; ring
    · simp [h, Matrix.diagonal]
  map_smul' a ρ := by
    ext x y
    by_cases h : x = y
    · simp [h, Matrix.diagonal]; ring
    · simp [h, Matrix.diagonal]; ring

/-- Orbits of `G` on ordered pairs of distinct labels. -/
abbrev Orbital (G : Subgroup (Equiv.Perm (Fin N))) :=
  MulAction.orbitRel.Quotient G (Fin 2 ↪ Fin N)

/-- Entrywise multiplication by a fixed matrix. -/
private def schur (C : Matrix (Fin N) (Fin N) ℂ) : MatrixMap (Fin N) (Fin N) ℂ where
  toFun ρ := Matrix.of fun x y => C x y * ρ x y
  map_add' ρ σ := by ext; simp [mul_add]
  map_smul' a ρ := by ext; simp [mul_left_comm]

private theorem schur_apply (C ρ : Matrix (Fin N) (Fin N) ℂ) (x y : Fin N) :
    schur C ρ x y = C x y * ρ x y := rfl

private theorem conj_apply (g : Equiv.Perm (Fin N)) (ρ : Matrix (Fin N) (Fin N) ℂ)
    (x y : Fin N) :
    (relabelling g * ρ * (relabelling g)ᴴ) (g x) (g y) = ρ x y := by
  simp [relabelling, Matrix.mul_apply, g.injective.eq_iff]

private theorem entry_zero {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {i : ι}
    (hi : M i i = 0) (j : ι) : M i j = 0 ∧ M j i = 0 := by
  have hd := (hM.submatrix ![i, j]).det_nonneg
  have hs : M j i = star (M i j) := (hM.isHermitian.apply j i).symm
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hi, zero_mul,
    zero_sub, hs] at hd
  have h0 : M i j = 0 := by
    have h1 : M i j * star (M i j) = ((Complex.normSq (M i j) : ℝ) : ℂ) := Complex.mul_conj _
    rw [h1, ← Complex.ofReal_neg, Complex.zero_le_real] at hd
    exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))
  exact ⟨h0, by rw [hs, h0, star_zero]⟩

/-- Fixing every basis projector forces a completely positive map to act entrywise. -/
private theorem eq_schur (Φ : MatrixMap (Fin N) (Fin N) ℂ) (hΦ : Φ.IsCompletelyPositive)
    (hfix : ∀ x, Φ (Matrix.single x x 1) = Matrix.single x x 1) :
    ∃ C : Matrix (Fin N) (Fin N) ℂ, C.PosSemidef ∧ (∀ x, C x x = 1) ∧ Φ = schur C := by
  have hP := (MatrixMap.choi_PSD_iff_CP_map Φ).mp hΦ
  have hzero : ∀ a b, a ≠ b → Φ.choi_matrix (a, b) (a, b) = 0 := by
    intro a b hab
    change Φ (Matrix.single b b 1) a a = 0
    rw [hfix, Matrix.single_apply_of_ne]
    exact fun h => hab h.1.symm
  refine ⟨Φ.choi_matrix.submatrix (fun x => (x, x)) (fun x => (x, x)), hP.submatrix _, ?_, ?_⟩
  · intro x
    change Φ (Matrix.single x x 1) x x = 1
    rw [hfix, Matrix.single_apply_same]
  · apply MatrixMap.choi_matrix_inj
    ext ⟨a, b⟩ ⟨a', b'⟩
    change Φ.choi_matrix (a, b) (a', b') =
      Φ.choi_matrix (a, a) (a', a') * (Matrix.single b b' (1 : ℂ)) a a'
    by_cases h : a = b
    · subst h
      by_cases h' : a' = b'
      · subst h'; simp
      · rw [(entry_zero hP (hzero a' b' h') (a, a)).2, Matrix.single_apply_of_ne, mul_zero]
        exact fun k => h' k.2.symm
    · rw [(entry_zero hP (hzero a b h) (a', b')).1, Matrix.single_apply_of_ne, mul_zero]
      exact fun k => h k.1.symm

private theorem schur_cp {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) :
    (schur C).IsCompletelyPositive := by
  rw [MatrixMap.choi_PSD_iff_CP_map]
  let V : Matrix (Fin N × Fin N) (Fin N) ℂ :=
    Matrix.of fun p z => if p.1 = z ∧ p.2 = z then 1 else 0
  convert hC.mul_mul_conjTranspose_same V using 1
  ext ⟨a, b⟩ ⟨a', b'⟩
  change C a a' * (Matrix.single b b' (1 : ℂ)) a a' = _
  have hV : ∀ (p : Fin N × Fin N) (z : Fin N),
      V p z = if z = p.1 then (if p.2 = p.1 then 1 else 0) else 0 := by
    intro p z
    by_cases hz : z = p.1
    · subst hz; simp [V]
    · simp [V, hz, Ne.symm hz]
  by_cases h : b = a <;> by_cases h' : b' = a' <;>
    simp [hV, Matrix.mul_apply, h, h']

private theorem schur_covariant (G : Subgroup (Equiv.Perm (Fin N)))
    (C : Matrix (Fin N) (Fin N) ℂ) :
    (∀ g ∈ G, ∀ ρ, schur C (relabelling g * ρ * (relabelling g)ᴴ) =
      relabelling g * schur C ρ * (relabelling g)ᴴ) ↔
      ∀ g ∈ G, ∀ x y, C (g x) (g y) = C x y := by
  refine forall₂_congr fun g _ => ⟨fun h x y => ?_, fun h ρ => ?_⟩
  · have := congrFun₂ (h (Matrix.single x y 1)) (g x) (g y)
    rw [schur_apply, conj_apply, conj_apply, schur_apply] at this
    simpa using this
  · ext a b
    obtain ⟨x, rfl⟩ := g.surjective a
    obtain ⟨y, rfl⟩ := g.surjective b
    rw [schur_apply, conj_apply, conj_apply, schur_apply, h]

variable (G : Subgroup (Equiv.Perm (Fin N)))

private def orb {x y : Fin N} (h : x ≠ y) : Orbital G :=
  Quotient.mk'' (Function.Embedding.embFinTwo h)

private theorem orb_eq_iff {x y a b : Fin N} (h : x ≠ y) (h' : a ≠ b) :
    orb G h = orb G h' ↔ ∃ g ∈ G, g a = x ∧ g b = y := by
  unfold orb
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.1, g.2, DFunLike.congr_fun hg 0, DFunLike.congr_fun hg 1⟩
  · rintro ⟨g, hg, h0, h1⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1

private theorem orb_surj (o : Orbital G) : ∃ (x y : Fin N) (h : x ≠ y), orb G h = o := by
  induction o using Quotient.inductionOn' with
  | h e =>
    refine ⟨e 0, e 1, e.injective.ne (by decide), ?_⟩
    unfold orb
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The Hermitian zero-diagonal matrix whose entry at `(x, y)` has real plus imaginary part
equal to the value of `f` on the orbit of `(x, y)`. -/
private def herm : (Orbital G → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun f := Matrix.of fun x y => if h : x = y then 0 else
    ⟨(f (orb G h) + f (orb G (Ne.symm h))) / 2, (f (orb G h) - f (orb G (Ne.symm h))) / 2⟩
  map_add' f k := by
    ext x y
    by_cases h : x = y
    · simp [h]
    · simp only [Matrix.of_apply, Matrix.add_apply, dite_eq_right h, Pi.add_apply]
      apply Complex.ext <;> simp <;> ring
  map_smul' r f := by
    ext x y
    by_cases h : x = y
    · simp [h]
    · simp only [Matrix.of_apply, Matrix.smul_apply, dite_eq_right h, Pi.smul_apply, RingHom.id_apply]
      apply Complex.ext <;> simp <;> ring

private theorem herm_diag (f : Orbital G → ℝ) (x : Fin N) : herm G f x x = 0 := by
  simp [herm]

private theorem herm_off (f : Orbital G → ℝ) {x y : Fin N} (h : x ≠ y) :
    herm G f x y = ⟨(f (orb G h) + f (orb G h.symm)) / 2,
      (f (orb G h) - f (orb G h.symm)) / 2⟩ := by
  simp [herm, h]

private theorem herm_read (f : Orbital G → ℝ) {x y : Fin N} (h : x ≠ y) :
    (herm G f x y).re + (herm G f x y).im = f (orb G h) := by
  rw [herm_off G f h]; ring

private theorem herm_isHermitian (f : Orbital G → ℝ) : (herm G f).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases h : x = y
  · subst h; simp [herm_diag]
  · rw [herm_off G f h, herm_off G f (Ne.symm h)]
    apply Complex.ext <;> simp <;> ring

private theorem herm_invariant (f : Orbital G → ℝ) (g : Equiv.Perm (Fin N)) (hg : g ∈ G)
    (x y : Fin N) : herm G f (g x) (g y) = herm G f x y := by
  by_cases h : x = y
  · subst h; simp [herm_diag]
  · have h' : g x ≠ g y := g.injective.ne h
    rw [herm_off G f h, herm_off G f h', (orb_eq_iff G h' h).mpr ⟨g, hg, rfl, rfl⟩,
      (orb_eq_iff G h'.symm (Ne.symm h)).mpr ⟨g, hg, rfl, rfl⟩]

/-- Every invariant Hermitian matrix with zero diagonal has the real encoding above. -/
private theorem exists_herm {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian)
    (hd : ∀ x, K x x = 0) (hinv : ∀ g ∈ G, ∀ x y, K (g x) (g y) = K x y) :
    ∃ f, K = herm G f := by
  refine ⟨Quotient.lift (fun e : Fin 2 ↪ Fin N => (K (e 0) (e 1)).re + (K (e 0) (e 1)).im) ?_, ?_⟩
  · rintro a b ⟨g, hg⟩
    have h0 : g.1 (b 0) = a 0 := DFunLike.congr_fun hg 0
    have h1 : g.1 (b 1) = a 1 := DFunLike.congr_fun hg 1
    simp only [← h0, ← h1, hinv g.1 g.2]
  · ext x y
    by_cases h : x = y
    · subst h; rw [hd, herm_diag]
    · rw [herm_off G _ h]
      have hs : K y x = star (K x y) := (hK.apply y x).symm
      change K x y = ⟨((K x y).re + (K x y).im + ((K y x).re + (K y x).im)) / 2,
        ((K x y).re + (K x y).im - ((K y x).re + (K y x).im)) / 2⟩
      rw [hs]
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      · simp

/-- Members of the family are the entrywise multipliers by `1 + herm f` that are
positive semidefinite. -/
private theorem mem_iff (Φ : MatrixMap (Fin N) (Fin N) ℂ) :
    Φ ∈ covariantDephasing G ↔ ∃ f, (1 + herm G f).PosSemidef ∧ Φ = schur (1 + herm G f) := by
  constructor
  · rintro ⟨hcp, hfix, hcov⟩
    obtain ⟨C, hC, hC1, rfl⟩ := eq_schur Φ hcp hfix
    have hinv := (schur_covariant G C).mp hcov
    obtain ⟨f, hf⟩ := exists_herm G (K := C - 1)
      (hC.isHermitian.sub Matrix.isHermitian_one) (fun x => by simp [hC1])
      (fun g hg x y => by simp [hinv g hg, Matrix.one_apply, g.injective.eq_iff])
    have h1 : 1 + herm G f = C := by rw [← hf]; abel
    exact ⟨f, by rw [h1]; exact hC, by rw [h1]⟩
  · rintro ⟨f, hpos, rfl⟩
    refine ⟨schur_cp hpos, fun x => ?_, (schur_covariant G _).mpr fun g hg x y => ?_⟩
    · ext a b
      rw [schur_apply]
      by_cases h : x = a ∧ x = b
      · obtain ⟨rfl, rfl⟩ := h
        simp [herm_diag]
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, mul_zero]
    · simp [herm_invariant G f g hg, Matrix.one_apply, g.injective.eq_iff]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every direction is available at a small positive scale. -/
private theorem exists_scale (f : Orbital G → ℝ) :
    ∃ t : ℝ, 0 < t ∧ (1 + herm G (t • f)).PosSemidef := by
  have h := IsSelfAdjoint.neg_algebraMap_norm_le_self (herm G f)
    (herm_isHermitian G f).isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at h
  have h1 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ (‖herm G f‖ + 1) • 1 + herm G f := by
    have h2 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ 1 := Matrix.PosSemidef.one.nonneg
    calc (0 : Matrix (Fin N) (Fin N) ℂ) ≤ (herm G f - -(‖herm G f‖ • 1)) + 1 :=
          add_nonneg (sub_nonneg.mpr h) h2
      _ = _ := by rw [add_smul, one_smul]; abel
  have hK : 0 < ‖herm G f‖ + 1 := by positivity
  refine ⟨(‖herm G f‖ + 1)⁻¹, inv_pos.mpr hK, ?_⟩
  have := (Matrix.nonneg_iff_posSemidef.mp h1).smul (inv_pos.mpr hK).le
  rwa [smul_add, smul_smul, inv_mul_cancel₀ hK.ne', one_smul, ← map_smul] at this

private theorem herm_const (c : ℝ) {x y : Fin N} (h : x ≠ y) :
    herm G (fun _ => c) x y = c := by
  rw [herm_off G _ h]
  apply Complex.ext <;> simp

private theorem uniform_eq (c : ℝ) :
    uniformDephasing (N := N) c = schur (1 + herm G fun _ => c) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [schur_apply]
  by_cases h : x = y
  · subst h
    simp [uniformDephasing, herm_diag]
    ring
  · simp [uniformDephasing, h, herm_const G c h]

private theorem uniform_range (hN : 2 ≤ N) (c : ℝ) :
    (1 + herm G fun _ => c).PosSemidef ↔ -1 / ((N : ℝ) - 1) ≤ c ∧ c ≤ 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hent : ∀ x y, (1 + herm G fun _ => c) x y = if x = y then 1 else (c : ℂ) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [herm_diag]
    · simp [h, herm_const G c h]
  rw [div_le_iff₀ (by linarith)]
  constructor
  · intro h
    constructor
    · have h1 := h.dotProduct_mulVec_nonneg (fun _ => 1)
      have h2 : (star (fun _ : Fin N => (1 : ℂ)) ⬝ᵥ ((1 + herm G fun _ => c) *ᵥ fun _ => 1)) =
          (((N : ℝ) * (1 + (N - 1) * c) : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, hent, Pi.star_apply, star_one, mul_one, one_mul]
        have : ∀ x : Fin N, (∑ y, if x = y then (1 : ℂ) else c) = 1 + (N - 1) * c := by
          intro x
          have : ∀ y, (if x = y then (1 : ℂ) else c) = c + if x = y then 1 - (c : ℂ) else 0 := by
            intro y; split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [h2, Complex.zero_le_real] at h1
      linarith [(mul_nonneg_iff_of_pos_left
        (by linarith : (0 : ℝ) < N)).mp h1]
    · have h1 := (h.submatrix ![(⟨0, by omega⟩ : Fin N), ⟨1, by omega⟩]).dotProduct_mulVec_nonneg
        ![1, -1]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.submatrix_apply, hent] at h1
      have h2 : (0 : ℂ) ≤ ((2 * (1 - c) : ℝ) : ℂ) := by
        refine h1.trans_eq ?_
        simp
        ring
      rw [Complex.zero_le_real] at h2
      linarith
  · rintro ⟨h1, h2⟩
    let J : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun _ _ => 1
    have hJ : J.PosSemidef := by
      convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin N => (1 : ℂ)) using 1
      ext; simp [J, Matrix.vecMulVec_apply]
    let Q : Matrix (Fin N) (Fin N) ℂ := (N : ℂ) • 1 - J
    have hJJ : J * J = (N : ℂ) • J := by ext; simp [J, Matrix.mul_apply]
    have hQH : Qᴴ = Q := by
      simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hJ.isHermitian.eq]
    have hQQ : Qᴴ * Q = (N : ℂ) • Q := by
      rw [hQH]
      simp only [Q, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hJJ,
        smul_sub]
      abel
    have hNpos : (0 : ℝ) < N := by linarith
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have key : (1 + herm G fun _ => c) =
        ((1 + (N - 1) * c) / N : ℝ) • J + ((1 - c) / (N * N) : ℝ) • (Qᴴ * Q) := by
      rw [hQQ]
      ext x y
      rw [hent]
      by_cases h : x = y
      · subst h
        simp [Q, J]
        field_simp
        ring
      · simp [Q, J, h]
        field_simp
        ring
    rw [key]
    exact (hJ.smul (div_nonneg (by linarith) hNpos.le)).add
      ((Matrix.posSemidef_conjTranspose_mul_self Q).smul
        (div_nonneg (by linarith) (by positivity)))

/-- Dephasing maps that commute with every relabelling in `G` all have the uniform form
`ρ ↦ c ρ + (1 - c) diag ρ` if and only if `G` is 2-transitive, and this is also equivalent to
their being exactly the maps of that form with `-1/(N-1) ≤ c ≤ 1`.
Every statement holds when `N ≤ 1`; at `N = 1` the quotient has the value zero. -/
theorem covariantDephasing_eq_uniform_iff :
    (covariantDephasing G ⊆ Set.range uniformDephasing ↔
      MulAction.IsMultiplyPretransitive G (Fin N) 2) ∧
    (covariantDephasing G =
        {Φ | ∃ c : ℝ, (-1 / ((N : ℝ) - 1) ≤ c ∧ c ≤ 1) ∧ Φ = uniformDephasing c} ↔
      MulAction.IsMultiplyPretransitive G (Fin N) 2) := by
  rw [MulAction.is_two_pretransitive_iff]
  suffices h : (covariantDephasing G ⊆ Set.range uniformDephasing →
      ∀ {a b c d : Fin N}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) ∧
      ((∀ {a b c d : Fin N}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) →
        covariantDephasing G =
          {Φ | ∃ c : ℝ, (-1 / ((N : ℝ) - 1) ≤ c ∧ c ≤ 1) ∧ Φ = uniformDephasing c}) by
    have hsub : covariantDephasing G =
          {Φ | ∃ c : ℝ, (-1 / ((N : ℝ) - 1) ≤ c ∧ c ≤ 1) ∧ Φ = uniformDephasing c} →
        covariantDephasing G ⊆ Set.range uniformDephasing := by
      rintro heq Φ hΦ
      rw [heq] at hΦ
      obtain ⟨c, -, rfl⟩ := hΦ
      exact ⟨c, rfl⟩
    exact ⟨⟨h.1, fun ht => hsub (h.2 ht)⟩, ⟨fun heq => h.1 (hsub heq), h.2⟩⟩
  constructor
  · intro heq a b c d hab hcd
    classical
    obtain ⟨t, ht, hpos⟩ := exists_scale G (Pi.single (orb G hcd) 1)
    have hmem := (mem_iff G _).mpr ⟨_, hpos, rfl⟩
    obtain ⟨r, hr⟩ := heq hmem
    replace hr := hr.symm
    rw [uniform_eq G r] at hr
    have hread : ∀ {x y : Fin N} (h : x ≠ y),
        (t • Pi.single (orb G hcd) 1 : Orbital G → ℝ) (orb G h) = r := by
      intro x y h
      have h1 := congrFun₂ (DFunLike.congr_fun hr (Matrix.single x y 1)) x y
      simp only [schur_apply, Matrix.single_apply_same, mul_one, Matrix.add_apply,
        Matrix.one_apply_ne h, zero_add] at h1
      exact (herm_read G _ h).symm.trans
        ((congrArg (fun z : ℂ => z.re + z.im) h1).trans (herm_read G (fun _ => r) h))
    have h1 := hread hcd
    have h2 := hread hab
    by_cases horb : orb G hcd = orb G hab
    · obtain ⟨g, hg, h3, h4⟩ := (orb_eq_iff G hcd hab).mp horb
      exact ⟨⟨g, hg⟩, h3, h4⟩
    · simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm horb),
        smul_eq_mul, mul_one, mul_zero] at h1 h2
      linarith
  · intro htrans
    have hsub : Subsingleton (Orbital G) := ⟨fun o o' => by
      obtain ⟨x, y, h, rfl⟩ := orb_surj G o
      obtain ⟨a, b, h', rfl⟩ := orb_surj G o'
      obtain ⟨g, h1, h2⟩ := htrans h' h
      exact (orb_eq_iff G h h').mpr ⟨g.1, g.2, h1, h2⟩⟩
    ext Φ
    rw [mem_iff, Set.mem_ofPred_eq]
    rcases le_or_gt 2 N with hN | hN
    · constructor
      · rintro ⟨f, hpos, rfl⟩
        let o : Orbital G := orb G (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩) (by simp)
        have hf : f = fun _ => f o := funext fun o' => congrArg f (Subsingleton.elim o' o)
        rw [hf] at hpos ⊢
        exact ⟨f o, (uniform_range G hN _).mp hpos, (uniform_eq G _).symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨_, (uniform_range G hN c).mpr hc, uniform_eq G c⟩
    · have hs : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
      have hz : ∀ f, herm G f = 0 := fun f => by
        ext x y
        rw [Subsingleton.elim y x, herm_diag, Matrix.zero_apply]
      have hN1 : (N : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hN
      simp only [uniform_eq G, hz, add_zero, exists_and_left, exists_and_right, exists_const]
      refine and_congr_left fun _ => ⟨fun _ => ⟨1, ?_, le_rfl⟩, fun _ => .one⟩
      interval_cases N <;> norm_num

/-- The real affine dimension of the family of covariant dephasing maps is the number of
orbits of `G` on ordered pairs of distinct labels. -/
theorem finrank_vectorSpan_covariantDephasing :
    Module.finrank ℝ (vectorSpan ℝ (covariantDephasing G)) = Nat.card (Orbital G) := by
  classical
  let L : (Orbital G → ℝ) →ₗ[ℝ] MatrixMap (Fin N) (Fin N) ℂ :=
    { toFun := fun f => schur (herm G f)
      map_add' := fun f k => by
        apply LinearMap.ext; intro ρ; ext x y
        simp [schur_apply, add_mul]
      map_smul' := fun r f => by
        apply LinearMap.ext; intro ρ; ext x y
        simp [schur_apply, mul_assoc] }
  have hdiff : ∀ f k, schur (1 + herm G f) - schur (1 + herm G k) = L (f - k) := by
    intro f k
    apply LinearMap.ext; intro ρ; ext x y
    simp only [L, LinearMap.sub_apply, Matrix.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      schur_apply, map_sub, Matrix.add_apply]
    ring
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext o
    obtain ⟨x, y, h, rfl⟩ := orb_surj G o
    have h1 := congrFun₂ (DFunLike.congr_fun hf (Matrix.single x y 1)) x y
    change herm G f x y * (Matrix.single x y (1 : ℂ)) x y = 0 at h1
    rw [Matrix.single_apply_same, mul_one] at h1
    rw [← herm_read G f h, h1]
    simp
  have hspan : vectorSpan ℝ (covariantDephasing G) = LinearMap.range L := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨Φ, hΦ, Ψ, hΨ, rfl⟩
      obtain ⟨f, -, rfl⟩ := (mem_iff G Φ).mp hΦ
      obtain ⟨k, -, rfl⟩ := (mem_iff G Ψ).mp hΨ
      exact ⟨f - k, (hdiff f k).symm⟩
    · rintro _ ⟨f, rfl⟩
      obtain ⟨t, ht, hpos⟩ := exists_scale G f
      have h0 : (1 + herm G 0).PosSemidef := by simpa using Matrix.PosSemidef.one
      have hv := vsub_mem_vectorSpan ℝ ((mem_iff G _).mpr ⟨_, hpos, rfl⟩)
        ((mem_iff G _).mpr ⟨_, h0, rfl⟩)
      rw [vsub_eq_sub, hdiff, sub_zero, map_smul] at hv
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using Submodule.smul_mem _ t⁻¹ hv
  rw [hspan, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing
