/- GID: D5/S3/QuantumBounds/CHSHEndpointMultiplicity
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/CHSHEndpointMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count both signed CHSH endpoints from the two local anticommutator kernels. -/

import D5.S3.QuantumBounds.CHSHSectorMultiplicity

/-! The finite Tsirelson endpoint multiplicities in terms of the local anticommutator kernels. -/

namespace D5.S3.QuantumBounds.CHSHEndpointMultiplicity

open Matrix Module.End CHSHSectorMultiplicity
open scoped Kronecker ComplexOrder

noncomputable section

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

local notation "endOf" => Matrix.toLinAlgEquiv'

private theorem sector_finrank_intertwine {M N U V : Matrix ι ι ℂ} {s : ℂ}
    (hUV : U * V = 1) (hVU : V * U = 1) (h : M * U = U * N) :
    Module.finrank ℂ (sector M s) = Module.finrank ℂ (sector N s) := by
  let e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.ofLinearMap (endOf U) (endOf V)
    (by
      change endOf U * endOf V = 1
      rw [← map_mul, hUV, map_one])
    (by
      change endOf V * endOf U = 1
      rw [← map_mul, hVU, map_one])
  have intertwine (v : ι → ℂ) : endOf M (e v) = e (endOf N v) := by
    change endOf M (endOf U v) = endOf U (endOf N v)
    simpa only [map_mul, Module.End.mul_apply] using congrArg (fun A => endOf A v) h
  refine (e.ofSubmodules (sector N s) (sector M s) ?_).finrank_eq.symm
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w ∈ eigenspace (endOf N) s at hw
    change e w ∈ eigenspace (endOf M) s
    rw [mem_eigenspace_iff, intertwine, mem_eigenspace_iff.mp hw, map_smul]
  · intro hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    change e.symm v ∈ eigenspace (endOf N) s
    rw [mem_eigenspace_iff]
    apply e.injective
    rw [← intertwine, map_smul, e.apply_symm_apply]
    exact mem_eigenspace_iff.mp hv

private theorem diagonal_sector_finrank (d : ι → ℂ) (s : ℂ) :
    Module.finrank ℂ (sector (diagonal d) s) = (Finset.univ.filter (fun i => d i = s)).card := by
  classical
  have hker : sector (diagonal d) s = LinearMap.ker (diagonal (fun i => d i - s)).toLin' := by
    ext v
    simp only [mem_eigenspace_iff, LinearMap.mem_ker, toLin'_apply, funext_iff,
      mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, sub_eq_zero]
  have hr := LinearMap.finrank_range_add_finrank_ker (diagonal (fun i => d i - s)).toLin'
  have hR : Module.finrank ℂ (LinearMap.range (diagonal (fun i => d i - s)).toLin') =
      (Finset.univ.filter (fun i => d i ≠ s)).card := by
    rw [← Matrix.toLin_eq_toLin', ← Matrix.rank_eq_finrank_range_toLin]
    rw [Matrix.rank_diagonal]
    simp [Fintype.card_subtype, sub_eq_zero]
  rw [hR, Module.finrank_fintype_fun_eq_card] at hr
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => d i = s)
  rw [Finset.card_univ] at hc
  rw [hker]
  exact Nat.add_left_cancel (hr.trans (Nat.add_comm _ _ ▸ hc.symm))

private def localCommutator (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • (X * Y - Y * X)

omit [DecidableEq ι] in
private theorem localCommutator_hermitian {X Y : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (localCommutator X Y).IsHermitian := by
  change (localCommutator X Y)ᴴ = localCommutator X Y
  rw [localCommutator, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, hX.eq, hY.eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

private theorem local_square {X Y : Matrix ι ι ℂ} (hX : X ^ 2 = 1) (hY : Y ^ 2 = 1) :
    (X * Y + Y * X) ^ 2 = (4 : ℂ) • 1 - localCommutator X Y ^ 2 := by
  have hXY : (X * Y) * (Y * X) = 1 := by
    rw [← mul_assoc, mul_assoc X, ← pow_two Y, hY, mul_one, ← pow_two, hX]
  have hYX : (Y * X) * (X * Y) = 1 := by
    rw [← mul_assoc, mul_assoc Y, ← pow_two X, hX, mul_one, ← pow_two, hY]
  rw [localCommutator, smul_pow, Complex.I_sq, neg_smul, one_smul, sub_neg_eq_add]
  simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, hXY, hYX]
  rw [show (4 : ℂ) • (1 : Matrix ι ι ℂ) = 4 • (1 : Matrix ι ι ℂ) by norm_cast]
  abel

private theorem hermitian_intertwine {H : Matrix ι ι ℂ} (h : H.IsHermitian) :
    H * (h.eigenvectorUnitary : Matrix ι ι ℂ) =
      (h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hspec := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  change H * U = _
  calc
    H * U = (U * diagonal (fun i => (h.eigenvalues i : ℂ)) * star U) * U :=
      congrArg (· * U) hspec
    _ = _ := by rw [mul_assoc, hU, mul_one]

private theorem local_sector_count (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian ∧ X ^ 2 = 1) (hY : Y.IsHermitian ∧ Y ^ 2 = 1) :
    let h := localCommutator_hermitian hX.1 hY.1
    let pos := (Finset.univ.filter (fun i => h.eigenvalues i = 2)).card
    let neg := (Finset.univ.filter (fun i => h.eigenvalues i = -2)).card
    (∀ i, |h.eigenvalues i| ≤ 2) ∧ pos = neg ∧
      Module.finrank ℂ (LinearMap.ker (X * Y + Y * X).toLin') = 2 * pos := by
  classical
  dsimp only
  let H := localCommutator X Y
  let N := X * Y + Y * X
  let h := localCommutator_hermitian hX.1 hY.1
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  let d (i : ι) := (h.eigenvalues i : ℂ)
  let q (i : ι) := (4 : ℂ) - d i ^ 2
  have hU : U * star U = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hD : H * U = U * diagonal d := hermitian_intertwine h
  have hN : N.IsHermitian := by
    change Nᴴ = N
    simp [N, hX.1.eq, hY.1.eq, add_comm]
  have hQ : N ^ 2 * U = U * diagonal q := by
    rw [local_square hX.2 hY.2, sub_mul, smul_mul_assoc, one_mul, pow_two, mul_assoc,
      hD, ← mul_assoc, hD, mul_assoc, diagonal_mul_diagonal, ← mul_one (a := (4 : ℂ) • U),
      smul_mul_assoc, ← mul_smul_comm, ← mul_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [q, pow_two]
    · simp [hij]
  have hcast (i : ι) : q i = ((4 - h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpos : (diagonal q).PosSemidef := by
    have hmat : (N * U)ᴴ * (N * U) = diagonal q := by
      rw [conjTranspose_mul, hN.eq, mul_assoc, ← mul_assoc N, ← pow_two, hQ,
        ← mul_assoc, ← star_eq_conjTranspose, hU', one_mul]
    rw [← hmat]
    exact posSemidef_conjTranspose_mul_self _
  have hbound (i : ι) : |h.eigenvalues i| ≤ 2 := by
    have hi := hpos.diag_nonneg (i := i)
    rw [diagonal_apply_eq, hcast, Complex.nonneg_iff] at hi
    have hreal : 0 ≤ 4 - h.eigenvalues i ^ 2 := by simpa only [Complex.ofReal_re] using hi.1
    rw [abs_le]
    constructor <;> nlinarith
  -- The first involution exchanges the positive and negative commutator sectors.
  have hxx : X * X = 1 := by simpa only [pow_two] using hX.2
  have hflip : H * X = X * (-H) := by
    have hcomm : commutator X Y * X = -(X * commutator X Y) := by
      rw [(local_anticommute X Y hX.2).1, neg_neg]
    change (Complex.I • commutator X Y) * X = X * (-(Complex.I • commutator X Y))
    rw [smul_mul_assoc, hcomm, ← smul_neg, mul_smul_comm, mul_neg]
  have hneg : sector (-H) (2 : ℂ) = sector H (-2) := by
    ext v
    rw [mem_eigenspace_iff, mem_eigenspace_iff]
    change endOf (-H) v = (2 : ℂ) • v ↔ endOf H v = (-2 : ℂ) • v
    rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul]
  have hsign := sector_finrank_intertwine (s := (2 : ℂ)) hxx hxx hflip
  rw [hneg] at hsign
  have count (r : ℝ) : Module.finrank ℂ (sector H (r : ℂ)) =
      (Finset.univ.filter (fun i => h.eigenvalues i = r)).card := by
    rw [sector_finrank_intertwine hU hU' hD, diagonal_sector_finrank]
    simp [d]
  have heq : (Finset.univ.filter (fun i => h.eigenvalues i = 2)).card =
      (Finset.univ.filter (fun i => h.eigenvalues i = -2)).card := by
    have hp := count 2
    have hn := count (-2)
    rw [show ((-2 : ℝ) : ℂ) = -2 by norm_num] at hn
    exact hp.symm.trans (hsign.trans hn)
  -- Squaring the Hermitian anticommutator preserves its kernel.
  have hker : LinearMap.ker N.toLin' = sector (N ^ 2) 0 := by
    ext v
    simpa [mem_eigenspace_iff, toLin'_apply, pow_two, hN.eq] using
      (conjTranspose_mul_self_mulVec_eq_zero N v).symm
  have hq (i : ι) : q i = 0 ↔ h.eigenvalues i = 2 ∨ h.eigenvalues i = -2 := by
    rw [hcast, Complex.ofReal_eq_zero]
    constructor
    · intro hi
      have hz : (h.eigenvalues i - 2) * (h.eigenvalues i + 2) = 0 := by nlinarith
      simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp hz
    · rintro (hi | hi) <;> rw [hi] <;> norm_num
  have hf : Finset.univ.filter (fun i => q i = 0) =
      Finset.univ.filter (fun i => h.eigenvalues i = 2) ∪
        Finset.univ.filter (fun i => h.eigenvalues i = -2) := by
    ext i
    simp [hq]
  have hd : Disjoint (Finset.univ.filter (fun i => h.eigenvalues i = 2))
      (Finset.univ.filter (fun i => h.eigenvalues i = -2)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    linarith
  refine ⟨hbound, heq, ?_⟩
  change Module.finrank ℂ (LinearMap.ker N.toLin') = _
  rw [hker, sector_finrank_intertwine hU hU' hQ, diagonal_sector_finrank, hf,
    Finset.card_union_of_disjoint hd, ← heq, two_mul]

private theorem mul_eq_four_iff {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    x * y = 4 ↔ (x = 2 ∧ y = 2) ∨ (x = -2 ∧ y = -2) := by
  constructor
  · intro h
    have habs : |x| * |y| = 4 := by rw [← abs_mul, h, abs_of_nonneg (by norm_num)]
    have hx' : |x| = 2 := by
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hy)]
    have hy' : |y| = 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg y)]
    rcases abs_choice x with hxp | hxn <;> rcases abs_choice y with hyp | hyn
    · exact Or.inl ⟨hxp.symm.trans hx', hyp.symm.trans hy'⟩
    · have hyneg : y = -2 := by linarith [hyn.symm.trans hy']
      rw [hxp.symm.trans hx', hyneg] at h
      norm_num at h
    · have hxneg : x = -2 := by linarith [hxn.symm.trans hx']
      rw [hxneg, hyp.symm.trans hy'] at h
      norm_num at h
    · exact Or.inr ⟨by linarith [hxn.symm.trans hx'], by linarith [hyn.symm.trans hy']⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private theorem area_sector_count (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian ∧ A₀ ^ 2 = 1) (hA₁ : A₁.IsHermitian ∧ A₁ ^ 2 = 1)
    (hB₀ : B₀.IsHermitian ∧ B₀ ^ 2 = 1) (hB₁ : B₁.IsHermitian ∧ B₁ ^ 2 = 1) :
    let a := Module.finrank ℂ (LinearMap.ker (A₀ * A₁ + A₁ * A₀).toLin')
    let b := Module.finrank ℂ (LinearMap.ker (B₀ * B₁ + B₁ * B₀).toLin')
    Even a ∧ Even b ∧ 2 * Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) 4) = a * b := by
  classical
  dsimp only
  let hA := localCommutator_hermitian hA₀.1 hA₁.1
  let hB := localCommutator_hermitian hB₀.1 hB₁.1
  let U := (hA.eigenvectorUnitary : Matrix m m ℂ)
  let V := (hB.eigenvectorUnitary : Matrix n n ℂ)
  let Apos := Finset.univ.filter (fun i => hA.eigenvalues i = 2)
  let Aneg := Finset.univ.filter (fun i => hA.eigenvalues i = -2)
  let Bpos := Finset.univ.filter (fun j => hB.eigenvalues j = 2)
  let Bneg := Finset.univ.filter (fun j => hB.eigenvalues j = -2)
  let d (p : m × n) := (hA.eigenvalues p.1 : ℂ) * (hB.eigenvalues p.2 : ℂ)
  obtain ⟨hAbound, hAsign, hArank⟩ := local_sector_count A₀ A₁ hA₀ hA₁
  obtain ⟨hBbound, hBsign, hBrank⟩ := local_sector_count B₀ B₁ hB₀ hB₁
  change Apos.card = Aneg.card at hAsign
  change Bpos.card = Bneg.card at hBsign
  change Module.finrank ℂ (LinearMap.ker (A₀ * A₁ + A₁ * A₀).toLin') = 2 * Apos.card at hArank
  change Module.finrank ℂ (LinearMap.ker (B₀ * B₁ + B₁ * B₀).toLin') = 2 * Bpos.card at hBrank
  have harea : area A₀ A₁ B₀ B₁ = localCommutator A₀ A₁ ⊗ₖ localCommutator B₀ B₁ := by
    change -((A₀ * A₁ - A₁ * A₀) ⊗ₖ (B₀ * B₁ - B₁ * B₀)) = _
    rw [localCommutator, localCommutator, smul_kronecker, kronecker_smul, smul_smul,
      ← pow_two, Complex.I_sq, neg_smul, one_smul]
  have hD : area A₀ A₁ B₀ B₁ * (U ⊗ₖ V) = (U ⊗ₖ V) * diagonal d := by
    rw [harea, ← mul_kronecker_mul, hermitian_intertwine hA, hermitian_intertwine hB,
      mul_kronecker_mul, diagonal_kronecker_diagonal]
  have hUV : (U ⊗ₖ V) * (star U ⊗ₖ star V) = 1 := by
    rw [← mul_kronecker_mul, show U * star U = 1 from Unitary.coe_mul_star_self _,
      show V * star V = 1 from Unitary.coe_mul_star_self _, one_kronecker_one]
  have hVU : (star U ⊗ₖ star V) * (U ⊗ₖ V) = 1 := by
    rw [← mul_kronecker_mul, show star U * U = 1 from Unitary.coe_star_mul_self _,
      show star V * V = 1 from Unitary.coe_star_mul_self _, one_kronecker_one]
  -- The product coordinates at area 4 come from the two same-sign endpoint pairs.
  have hindices : Finset.univ.filter (fun p => d p = 4) =
      Apos ×ˢ Bpos ∪ Aneg ×ˢ Bneg := by
    ext p
    have hreal : d p = 4 ↔ hA.eigenvalues p.1 * hB.eigenvalues p.2 = 4 := by
      change (hA.eigenvalues p.1 : ℂ) * (hB.eigenvalues p.2 : ℂ) = 4 ↔ _
      exact_mod_cast (Iff.rfl :
        hA.eigenvalues p.1 * hB.eigenvalues p.2 = 4 ↔
        hA.eigenvalues p.1 * hB.eigenvalues p.2 = 4)
    simpa [Apos, Aneg, Bpos, Bneg, hreal] using
      mul_eq_four_iff (hAbound p.1) (hBbound p.2)
  have hd : Disjoint (Apos ×ˢ Bpos) (Aneg ×ˢ Bneg) := by
    refine Finset.disjoint_left.mpr fun p hp hn => ?_
    have hp' : hA.eigenvalues p.1 = 2 := by simpa [Apos] using
      (Finset.mem_product.mp hp).1
    have hn' : hA.eigenvalues p.1 = -2 := by simpa [Aneg] using
      (Finset.mem_product.mp hn).1
    linarith
  rw [hArank, hBrank]
  refine ⟨⟨Apos.card, two_mul _⟩, ⟨Bpos.card, two_mul _⟩, ?_⟩
  rw [sector_finrank_intertwine hUV hVU hD, diagonal_sector_finrank, hindices,
    Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    ← hAsign, ← hBsign]
  ring

/-- For finite Hermitian involutions, each signed Tsirelson endpoint has multiplicity
one quarter of the product of the two local anticommutator kernel dimensions.
Both local kernel dimensions are even. -/
theorem endpointMultiplicity (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian ∧ A₀ ^ 2 = 1) (hA₁ : A₁.IsHermitian ∧ A₁ ^ 2 = 1)
    (hB₀ : B₀.IsHermitian ∧ B₀ ^ 2 = 1) (hB₁ : B₁.IsHermitian ∧ B₁ ^ 2 = 1) :
    let a := Module.finrank ℂ (LinearMap.ker (A₀ * A₁ + A₁ * A₀).toLin')
    let b := Module.finrank ℂ (LinearMap.ker (B₀ * B₁ + B₁ * B₀).toLin')
    let r : ℂ := ((2 * Real.sqrt 2 : ℝ) : ℂ)
    let S := chsh A₀ A₁ B₀ B₁
    Even a ∧ Even b ∧
      4 * Module.finrank ℂ (sector S r) = a * b ∧
      4 * Module.finrank ℂ (sector S (-r)) = a * b := by
  dsimp only
  let r : ℂ := ((2 * Real.sqrt 2 : ℝ) : ℂ)
  have hsq : r ^ 2 = 8 := by
    have hreal : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    dsimp only [r]
    exact_mod_cast hreal
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at hsq
    norm_num at hsq
  have hd (t : ℂ) (ht : t ≠ 0) (htsq : t ^ 2 = 8) :=
    balancedSectorDimension A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ t ht
      (by rw [htsq]; norm_num)
  have hp := hd r hr hsq
  have hn := hd (-r) (neg_ne_zero.mpr hr) (by simpa only [neg_sq] using hsq)
  rw [hsq, show (8 : ℂ) - 4 = 4 by norm_num] at hp
  rw [neg_sq, hsq, show (8 : ℂ) - 4 = 4 by norm_num] at hn
  obtain ⟨ha, hb, h⟩ := area_sector_count A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  refine ⟨ha, hb, ?_, ?_⟩
  · simpa [hp, ← mul_assoc] using h
  · simpa [hn, ← mul_assoc] using h

end
end D5.S3.QuantumBounds.CHSHEndpointMultiplicity
