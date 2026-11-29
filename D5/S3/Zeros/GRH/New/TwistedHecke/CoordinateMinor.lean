/- GID: D5/S3/Zeros/GRH/New/TwistedHecke/CoordinateMinor
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/TwistedHecke/CoordinateMinor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Capped full minors for the coordinate matrix of a single twisted Hecke operator. -/

import D5.S3.Zeros.GRH.New.TwistedHecke.ElementaryDivisors

/-! A determinant divisibility bound for the single twisted Hecke operator in its
reindexed coordinate basis. -/

namespace TwistingData

open Matrix IsLocalRing Function Module Finset Fintype Kronecker Equiv Ideal Pointwise MatMul
open D5.S3.Zeros.GRH.New.Core

set_option autoImplicit false

attribute [local simp] dotProduct prod_prod_type prod_eq_zero_iff mul_sum sum_mul vecMul
  sum_prod_type mulVec Matrix.map
attribute [local simp ←] map_mul kroneckerPi_mul Matrix.mul_apply
attribute [-simp] Matrix.one_apply _root_.map_inv

variable {N k n : ℕ} {W O X H : Type} [NeZero N] [CommRing W] [IsLocalRing W]
  [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O] (T : TwistingData N W O)
  [Fintype X] [Fintype H]

open Classical in
set_option maxHeartbeats 4000000 in
/-- For the actual coordinate matrix of a single twisted Hecke operator, some full column
minor after adjoining the cap `p^m I` is nonzero and divides `p^e`, where
`e ≤ (z + κ * m + y) * (Fintype.card X * Fintype.card I)`. -/
theorem exists_twisted_hecke_capped_minor (hp : ¬IsUnit (T.p : O)) {r ℓ κ y z}
    (big : HeckeSizes T.P T.o₀ N k n r ℓ κ y z) {I : Type}
    [Fintype (_ ⧸ parahoric W (twoBlock k r))] [Fintype I]
    (src : X × _ ⧸ parahoric W (twoBlock k r) → X)
    (g : _ → GL (Fin k) W) (u : _ → GL H O)
    (J : I ≃ (ZMod N → Monomials (Fin k) n) × H)
    (hs : Injective fun e ↦ ((src e, ↑(transposeGL (g e))⁻¹) :
      X × _ ⧸ parahoric W (twoBlock k r))) (m : ℕ) :
    let E := (H × X) × (ZMod N → Monomials (Fin k) n)
    let A : Matrix E E O := Matrix.of fun ((i, c), α) ((j, x), β) ↦
      ∑ b, if src (c, b) = x then
        u (c, b) i j * (T.letterRep n (g (c, b)) *
          diagonal ((T.p : O) ^ T.depth k n r ·) * T.letterRep n b.out⁻¹) β α
        else 0
    ∃ (e : ℕ) (s : E ↪ E ⊕ E),
      (e : ℝ) ≤ (z + κ * m + y) * (Fintype.card X * Fintype.card I) ∧
      ((A.fromCols ((T.p : O) ^ m • (1 : Matrix E E O))).submatrix id s).det ≠ 0 ∧
      ((A.fromCols ((T.p : O) ^ m • (1 : Matrix E E O))).submatrix id s).det ∣ (T.p : O) ^ e := by
  intro E A
  have ⟨_, _, _, _, e, h1, _⟩ := big
  let K := (k + k ^ 2) * (T.o₀ * N) * N
  let c := 2 * K + 2
  let S := T.map (residue O)
  have ha : @Fin.val k ⟨r - 1, by lia⟩ + 1 = @Fin.val k ⟨r, by lia⟩ := by lia
  obtain ⟨hu, _, x, hm⟩ := (T.w_sq ▸ hp) ∘ .pow 2, CharP.of_eq_zero S.prime
    ((residue_eq_zero_iff _).2 hp), Finite.exists_le (T.depth k n r)
  obtain ⟨U, U', ⟨b, Z, hZ, hZ', hρ⟩, ⟨Q, d, R, hj, h₀, hR, hQ⟩, Q', d', R', j', h₁, hR', hQ'⟩ :=
    S.index_mul_finrank_excessCond_le ha big, S.sum_finrank_deepForms_le big x, T.exists_projector c
    hp ha y e h1, T.exists_depth_factorization c ha.le hm _ _ ((prodAssoc H ..).symm.surjective.comp
    (surjective_id.prodMap hs.bijective_of_finite.2)), T.exists_depth_factorization c ha.le hm (.map
    id (·.1)) (·.2.2.out⁻¹) (⟨prodAssoc H X _ ·, by simp⟩)
  let cap := (T.p : O) ^ m
  have hp0 : (T.p : O) ≠ 0 := Nat.cast_ne_zero.mpr T.prime.ne_zero
  have hcap : cap ≠ 0 := pow_ne_zero _ hp0
  have haPow : (T.p : O) ^ K = T.w ^ (2 * K) := by
    rw [pow_mul T.w 2 K, T.w_sq]
  let Wt := blockDiagonal (u · |>.1) ⊗ₖ diagonal b
  let β : Matrix E _ O := Q'ᵀ * Wt
  let C : Matrix E E O := β * Q
  obtain ⟨l, L, s₀, _, hminor⟩ := T.of_pairing_capped_minor Q
    (blockDiagonal (u · |>.2) ⊗ₖ Z * R'ᵀ) R β ((T.p : O) ^ K) cap hR hu
    (fun i j ↦ by
      rw [haPow]
      grw [← pow_succ, one_le_two]
      convert univ.dvd_sum fun y _ ↦ hZ' _ (hQ' (Pi.single i 1) y (by bound)) (R' j ⟨y, ·⟩)
      simp [β, Wt, ← transpose_eq_one.2 hR', ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, w_sq,
        ← blockDiagonal_mul, mul_apply, diagonal, blockDiagonal_apply, one_apply, mul_assoc, pow_mul, K])
    (fun v _ _ h x γ hγ β hβ e ↦ by
      rw [haPow] at h
      simpa [← pow_succ, pow_dvd_pow_iff T.w_ne_zero hu, c, e, mem_span_singleton, Pi.smul_comp,
        -mulVec] using (Set.mem_of_eq_of_mem (congr($h ∘ (x, ·)).symm.trans (by
        rw [← mulVec_mulVec, ← (vec_bijective.2 (R'ᵀ *ᵥ _)).choose_spec, kronecker_mulVec_vec]; ext
        simp; rfl)) (sub_mem (hQ v x (by bound)) (hZ _)) γ hγ β hβ))
    (by rw [haPow]; exact mul_ne_zero (pow_ne_zero _ T.w_ne_zero) T.w_ne_zero) hcap
  let B : Matrix E E O := diagonal fun i ↦ b i.2
  let G := GL (Fin k) W ⧸ parahoric W (twoBlock k r)
  let Mon := ZMod N → Monomials (Fin k) n
  -- The block diagonal keeps the sampled coset, and the diagonal weight is moved
  -- to the input using the invariant pairing for the letter representation.
  have hweighted (i : H) (c₀ : X) (q : G) (ν : Mon) (j : H) (x₀ : X) (δ : Mon) :
      (Wt * (Q * d)) ((i, (c₀, q)), ν) ((j, x₀), δ) =
        if src (c₀, q) = x₀ then
          u (c₀, q) i j * (T.w ^ T.depth k n r ν * (b δ * T.letterRep n (g (c₀, q)) δ ν))
        else 0 := by
    classical
    calc
      _ = ∑ h : H, (u (c₀, q) i h * b ν) * (Q * d) ((h, (c₀, q)), ν) ((j, x₀), δ) := by
        rw [Matrix.mul_apply]
        simp only [Fintype.sum_prod_type, Wt, Matrix.kronecker_apply, blockDiagonal_apply,
          diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, mem_univ,
          ite_true]
      _ = _ := by
        erw [hj]
        by_cases hx : src (c₀, q) = x₀
        · simp only [Matrix.of_apply, Prod.map_apply', id_eq, Prod.mk.injEq, hx, and_true, ite_true,
            Matrix.diagonal_mul,
            mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ]
          rw [show (u (c₀, q) i j * b ν) *
              (T.w ^ T.depth k n r ν * T.letterRep n (transposeGL (g (c₀, q))) ν δ) =
              u (c₀, q) i j * (T.w ^ T.depth k n r ν *
                (b ν * T.letterRep n (transposeGL (g (c₀, q))) ν δ)) by ac_rfl, hρ]
        · simp [Prod.map_apply', hx]
  have hcoord : d'ᵀ * C * d = A * B := by
    change d'ᵀ * ((Q'ᵀ * Wt) * Q) * d = A * B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc d'ᵀ Q'ᵀ, ← Matrix.transpose_mul]
    erw [j']
    ext ⟨⟨i, c₀⟩, α⟩ ⟨⟨j, x₀⟩, δ⟩
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [transpose_apply, Matrix.of_apply, Prod.map_apply', id_eq, Prod.mk.injEq, ite_and,
      Matrix.diagonal_mul,
      hweighted, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', mem_univ, ite_true, sum_const_zero, A, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hx : src (c₀, q) = x₀
    · simp only [hx, ite_true]
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ν _
      rw [Matrix.mul_diagonal, ← T.w_sq, sq, mul_pow]
      ac_rfl
    · simp [hx]

  -- Splitting the columns of the identity selected by a minor into their two row blocks
  -- gives the two square witnesses for the capped product theorem.
  let P (s : E ↪ E ⊕ E) : Matrix (E ⊕ E) E O :=
    (1 : Matrix (E ⊕ E) (E ⊕ E) O).submatrix id s
  let Lsel (s : E ↪ E ⊕ E) := (P s).submatrix Sum.inl id
  let Rsel (s : E ↪ E ⊕ E) := (P s).submatrix Sum.inr id
  have hselector (F : Matrix E E O) (s : E ↪ E ⊕ E) :
      (F.fromCols (cap • (1 : Matrix E E O))).submatrix id s =
        F * Lsel s + cap • Rsel s := by
    have hrows : fromRows (Lsel s) (Rsel s) = P s := by ext (i | i) j <;> rfl
    rw [← Matrix.one_mul (Rsel s), ← Matrix.smul_mul, ← Matrix.fromCols_mul_fromRows, hrows]
    exact (Matrix.mul_submatrix_one (Equiv.refl _) s _).symm
  obtain ⟨s₁, _, hprod₁⟩ := exists_capped_minor_dvd_det_mul C d cap hcap
  have hright := hprod₁ (Lsel s₀) (Rsel s₀) 1 0
  rw [← hselector C s₀, smul_zero, add_zero, Matrix.mul_one] at hright
  obtain ⟨s₂, _, hprod₂⟩ := exists_capped_minor_dvd_det_mul d'ᵀ (C * d) cap hcap
  have hleft := hprod₂ 1 0 (Lsel s₁) (Rsel s₁)
  rw [← hselector (C * d) s₁, smul_zero, add_zero, Matrix.mul_one, Matrix.det_transpose,
    ← Matrix.mul_assoc, hcoord] at hleft
  have hfactor : (A * B).fromCols (cap • (1 : Matrix E E O)) =
      (A.fromCols (cap • (1 : Matrix E E O))) *
        Matrix.fromBlocks B 0 0 (1 : Matrix E E O) := by
    simp [Matrix.fromCols_mul_fromBlocks]
  have hselected : ((A * B).fromCols (cap • (1 : Matrix E E O))).submatrix id s₂ =
      (A.fromCols (cap • (1 : Matrix E E O))) *
        (Matrix.fromBlocks B 0 0 (1 : Matrix E E O) * P s₂) := by
    rw [← Matrix.mul_assoc, ← hfactor]
    exact (Matrix.mul_submatrix_one (Equiv.refl _) s₂ _).symm
  let capInr : E ↪ E ⊕ E := ⟨Sum.inr, Sum.inr_injective⟩
  have hnonzero : ∃ s : E ↪ E ⊕ E,
      ((A.fromCols (cap • (1 : Matrix E E O))).submatrix id s).det ≠ 0 := by
    refine ⟨capInr, ?_⟩
    change (cap • (1 : Matrix E E O)).det ≠ 0
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hcap
  obtain ⟨s, hs, hfixed⟩ := exists_maximal_minor_dvd_det_mul _ hnonzero
  have hdiv := (hfixed _).trans ((congrArg Matrix.det hselected).symm.dvd.trans hleft)
  let D := ∑ τ ∈ range x, finrank (ResidueField O)
    ((H × X) → S.deepForms k n r τ)
  have hpow : T.w ^ D * ((((T.p : O) ^ K) ^ card E * cap ^ l) * T.w ^ D) =
      (T.p : O) ^ (D + K * card E + m * l) := by
    calc
      _ = (T.w ^ D * T.w ^ D) * (((T.p : O) ^ K) ^ card E * cap ^ l) := by ac_rfl
      _ = _ := by
        rw [← mul_pow, ← sq, T.w_sq, ← pow_mul (T.p : O) K (card E),
          show cap ^ l = ((T.p : O) ^ m) ^ l from rfl, ← pow_mul (T.p : O) m l]
        simp only [pow_add]
        ac_rfl
  refine ⟨D + K * card E + m * l, s, ?_, hs, ?_⟩
  · grw [← (by bound : (c : ℝ) / 2 ≤ y)]
    simp [D, E, Subgroup.index, card_congr J, c, ← mul_sum] at L U U' ⊢
    rify at L
    linear_combination (norm := linarith!) ↑m * L + card X * card H * (↑m * U + U')
  · exact hdiv.trans ((mul_dvd_mul h₁ (hright.trans (mul_dvd_mul hminor h₀))).trans hpow.dvd)

end TwistingData
