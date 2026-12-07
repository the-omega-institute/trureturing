/- GID: D5/S3/LinearAlgebra/Matrix/PhaseDualDefect
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PhaseDualDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The feasible singular-compression diagonals of a positive definite matrix with common diagonal form an interval determined by its maximum inverse phase energy. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! The dual phase problem for a lost residual direction in prefix-fidelity calibration. -/
noncomputable section
open Matrix
open scoped ComplexOrder

namespace D5.S3.LinearAlgebra.Matrix.PhaseDualDefect

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def energy {n : ℕ} (B : Mat n) (x : Vec n) : ℝ := (star x ⬝ᵥ (B *ᵥ x)).re
def mass {n : ℕ} (x : Vec n) : ℝ := ∑ i, ‖x i‖
def phase {n : ℕ} (z : Vec n) : Prop := ∀ i, ‖z i‖ = 1

private lemma schwarz {n : ℕ} {B : Mat n} (hB : B.PosSemidef) (x y : Vec n) :
    ‖star x ⬝ᵥ (B *ᵥ y)‖ ^ 2 ≤ energy B x * energy B y := by
  let := B.toSeminormedAddCommGroup hB
  let := B.toInnerProductSpace hB
  have h := @inner_mul_inner_self_le ℂ _ _ _ _ x y
  rw [norm_inner_symm y x] at h
  change ‖(B *ᵥ y) ⬝ᵥ star x‖ * ‖(B *ᵥ y) ⬝ᵥ star x‖ ≤
    ((B *ᵥ x) ⬝ᵥ star x).re * ((B *ᵥ y) ⬝ᵥ star y).re at h
  simpa only [energy, sq, dotProduct_comm (star x), dotProduct_comm (star y)] using h

private def aligned (a : ℂ) : ℂ := if a = 0 then 1 else a / ‖a‖
private lemma aligned_unit (a : ℂ) : ‖aligned a‖ = 1 := by
  by_cases h : a = 0 <;> simp [aligned, h]
private lemma aligned_value (a : ℂ) : star a * aligned a = (‖a‖ : ℂ) := by
  by_cases h : a = 0
  · simp [h, aligned]
  · simp only [aligned, h, ↓reduceIte, ← mul_div_assoc, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_div]
    congr 1
    field_simp

private lemma support {n : ℕ} {z : Vec n} (hz : phase z) (x : Vec n) :
    ‖star x ⬝ᵥ z‖ ≤ mass x := by
  unfold dotProduct mass
  refine (norm_sum_le _ _).trans_eq ?_
  have h : ∀ i, ‖z i‖ = 1 := hz
  simp [h]

private lemma align_norm {n : ℕ} (x : Vec n) :
    ‖star x ⬝ᵥ (fun i => aligned (x i))‖ = mass x := by
  simp only [dotProduct, Pi.star_apply, aligned_value, ← Complex.ofReal_sum, Complex.norm_real]
  exact Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)

private lemma cancel_inv {n : ℕ} {B : Mat n} (hB : B.PosDef) (z : Vec n) :
    B *ᵥ (B⁻¹ *ᵥ z) = z := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]

private lemma inverse_energy {n : ℕ} {B : Mat n} (hB : B.PosDef) (z : Vec n) :
    energy B (B⁻¹ *ᵥ z) = energy B⁻¹ z := by
  unfold energy
  rw [cancel_inv hB, star_mulVec, dotProduct_mulVec, hB.inv.isHermitian.eq]

private lemma compact_max {n : ℕ} (Q : Mat n) :
    ∃ z : Vec n, phase z ∧ ∀ u, phase u → energy Q u ≤ energy Q z := by
  let S : Set (Vec n) := Set.univ.pi fun _ => Metric.sphere (0:ℂ) 1
  have mem (z : Vec n) : z ∈ S ↔ phase z := by simp [S, Set.mem_pi, phase]
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hc : Continuous (energy Q) := by
    unfold energy dotProduct mulVec
    fun_prop
  obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn ⟨fun _ => 1, (mem _).mpr (by simp [phase])⟩ hc.continuousOn
  exact ⟨z, (mem z).mp hz, fun u hu => hmax ((mem u).mpr hu)⟩

/-- The phase maximum equals the attained maximum of the coordinate one-norm Rayleigh quotient. -/
theorem phase_duality {n : ℕ} [NeZero n] (B : Mat n) (hB : B.PosDef) :
    ∃ z : Vec n, phase z ∧ (B⁻¹ *ᵥ z) ≠ 0 ∧
      (∀ u, phase u → energy B⁻¹ u ≤ energy B⁻¹ z) ∧
      (∀ y : Vec n, mass y ^ 2 ≤ energy B⁻¹ z * energy B y) ∧
      mass (B⁻¹ *ᵥ z) ^ 2 = energy B⁻¹ z * energy B (B⁻¹ *ᵥ z) := by
  obtain ⟨z, hz, hmax⟩ := compact_max B⁻¹
  have ub (y : Vec n) : mass y ^ 2 ≤ energy B⁻¹ z * energy B y := by
    let u : Vec n := fun i => aligned (y i)
    have hu : phase u := fun i => aligned_unit _
    have h := schwarz hB.posSemidef y (B⁻¹ *ᵥ u)
    rw [cancel_inv hB, inverse_energy hB, align_norm] at h
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hmax u hu) (hB.posSemidef.re_dotProduct_nonneg y))
  let x : Vec n := B⁻¹ *ᵥ z
  have hx : x ≠ 0 := by
    intro h
    have he := cancel_inv hB z
    change B *ᵥ x = z at he
    rw [h, mulVec_zero] at he
    have hh := hz 0
    simp [← he] at hh
  refine ⟨z,hz,hx,hmax,ub,le_antisymm (ub x) ?_⟩
  have ex : energy B x = energy B⁻¹ z := inverse_energy hB z
  have lower : energy B x ≤ mass x := by
    have := support hz x
    change (star x ⬝ᵥ (B *ᵥ x)).re ≤ _
    rw [show B *ᵥ x = z from cancel_inv hB z]
    exact (Complex.re_le_norm _).trans this
  have nn := hB.posSemidef.re_dotProduct_nonneg x
  change 0 ≤ energy B x at nn
  rw [← ex]
  nlinarith [mul_self_le_mul_self nn lower]

private lemma basis_pair {n : ℕ} (D : Mat n) (i j : Fin n) :
    star (Pi.single i (1:ℂ)) ⬝ᵥ (D *ᵥ Pi.single j 1) = D i j := by
  rw [← Pi.single_star, star_one, mulVec_single_one, single_dotProduct]
  simp

private lemma entry_bound {n : ℕ} {D : Mat n} (hD : D.PosSemidef) {δ : ℝ}
    (hd : ∀ i, D i i = (δ:ℂ)) (i j : Fin n) : ‖D i j‖ ≤ δ := by
  have h := schwarz hD (Pi.single i 1) (Pi.single j 1)
  simp only [energy, basis_pair, hd, Complex.ofReal_re] at h
  have hn := hD.re_dotProduct_nonneg (Pi.single i 1)
  rw [basis_pair, hd] at hn
  change 0 ≤ δ at hn
  nlinarith [norm_nonneg (D i j)]

private lemma loss_envelope {n : ℕ} {D : Mat n} (hD : D.PosSemidef) {δ : ℝ}
    (hd : ∀ i, D i i = (δ:ℂ)) (x : Vec n) : energy D x ≤ δ * mass x ^ 2 := by
  calc
    energy D x ≤ ‖star x ⬝ᵥ (D *ᵥ x)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖x i‖ * ∑ j, δ * ‖x j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simp only [Pi.star_apply, norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      change ‖∑ j, D i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (entry_bound hD hd i j) (norm_nonneg _)
    _ = δ * mass x ^ 2 := by simp only [mass, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private def loss {n : ℕ} (z : Vec n) (t : ℝ) : Mat n :=
  (t:ℂ) • vecMulVec z (star z)

private lemma loss_pair {n : ℕ} (z x : Vec n) (t : ℝ) :
    star x ⬝ᵥ (loss z t *ᵥ x) = (t * ‖star z ⬝ᵥ x‖ ^ 2 : ℝ) := by
  have conjpair : star (star z ⬝ᵥ x) = star x ⬝ᵥ z := by
    rw [star_dotProduct,star_star,dotProduct_comm]
  have hv : loss z t *ᵥ x = ((t:ℂ) * (star z ⬝ᵥ x)) • z := by
    ext i
    simp [loss, mulVec, dotProduct, vecMulVec, Finset.mul_sum, Pi.smul_apply]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hv, dotProduct_smul, smul_eq_mul, ← conjpair, Complex.ofReal_mul]
  rw [Complex.star_def, mul_assoc, Complex.mul_conj']
  norm_cast

private lemma loss_psd {n : ℕ} (z : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    (loss z t).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · unfold loss
    exact (posSemidef_vecMulVec_self_star z).isHermitian.smul (show IsSelfAdjoint (t:ℂ) from by simp [IsSelfAdjoint])
  · rw [loss_pair]; exact_mod_cast mul_nonneg ht (sq_nonneg _)

private lemma diag_loss {n : ℕ} {z : Vec n} (hz : phase z) (t : ℝ) (i : Fin n) :
    loss z t i i = t := by
  change (t:ℂ) * (z i * star (z i)) = _
  rw [Complex.star_def, Complex.mul_conj', hz i]; simp

/-- The largest common retained diagonal with a nonzero lost direction, on any positive
definite complex correlation matrix. -/
private theorem greatest_diagonal {n : ℕ} [NeZero n] (B : Mat n) (hB : B.PosDef)
    (d : ℝ) (diag : ∀ i, B i i = (d : ℂ)) :
    ∃ z : Vec n, phase z ∧ (∀ u, phase u → energy B⁻¹ u ≤ energy B⁻¹ z) ∧
      IsGreatest {r : ℝ | ∃ C : Mat n, C.PosSemidef ∧ (B-C).PosSemidef ∧
        (∀ i, C i i = (r:ℂ)) ∧ ∃ x : Vec n, x ≠ 0 ∧ C *ᵥ x = 0} (d - 1 / energy B⁻¹ z) := by
  obtain ⟨z, hz, _, hmax, hub, _⟩ := phase_duality B hB
  let H := energy B⁻¹ z
  have zn : z ≠ 0 := fun h => by simpa [h] using hz 0
  have hH : 0 < H := hB.inv.re_dotProduct_pos zn
  let D := loss z (1/H)
  have hD : D.PosSemidef := loss_psd z (by positivity)
  let y : Vec n := B⁻¹ *ᵥ z
  have hy : B *ᵥ y = z := cancel_inv hB z
  have yn : y ≠ 0 := fun e => zn (by simpa [e] using hy.symm)
  have quad (x : Vec n) : (star x ⬝ᵥ (B *ᵥ x)) = (energy B x : ℂ) := by
    have h := (Complex.nonneg_iff.mp (hB.posSemidef.dotProduct_mulVec_nonneg x)).2
    exact Complex.ext rfl (by simpa using h.symm)
  have val (x : Vec n) :
      star x ⬝ᵥ ((B-D) *ᵥ x) = ((energy B x - 1 / H * ‖star z ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, dotProduct_sub, quad, loss_pair, Complex.ofReal_sub]
  have flip (x : Vec n) : ‖star z ⬝ᵥ x‖ = ‖star x ⬝ᵥ z‖ := by
    rw [← norm_star (star z ⬝ᵥ x), star_dotProduct, star_star, dotProduct_comm]
  have hc : (B-D).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (hB.isHermitian.sub hD.isHermitian) (fun x => ?_)
    rw [val]
    apply Complex.zero_le_real.mpr
    rw [sub_nonneg, flip]
    have bound := schwarz hB.posSemidef x y
    change ‖star x ⬝ᵥ (B *ᵥ y)‖ ^ 2 ≤ energy B x * energy B y at bound
    rw [hy, show energy B y = H from inverse_energy hB z] at bound
    exact (by rw [one_div, ← div_eq_inv_mul]; exact (div_le_iff₀ hH).mpr bound)
  refine ⟨z, hz, hmax, ⟨⟨B-D,hc,by simpa using hD,fun i => ?_, y,yn,?_⟩,?_⟩⟩
  · simp [D, H, diag i, diag_loss hz]
  · apply (hc.dotProduct_mulVec_zero_iff).mp
    have eq := quad y
    change star y ⬝ᵥ (B *ᵥ y) = _ at eq
    rw [hy, show energy B y = H from inverse_energy hB z] at eq
    rw [val, flip, eq, Complex.norm_real, Real.norm_of_nonneg hH.le,
      show energy B y = H from inverse_energy hB z]
    field_simp
    simp
  · rintro r ⟨C, _, hd, hdiag, x, hx, hcx⟩
    have dd (i : Fin n) : (B-C) i i = ((d-r : ℝ):ℂ) := by simp [diag, hdiag]
    have en : energy (B-C) x = energy B x := by simp [energy, sub_mulVec, hcx]
    have he : 0 < energy B x := hB.re_dotProduct_pos hx
    have upper := loss_envelope hd dd x
    rw [en] at upper
    have nn := hd.re_dotProduct_nonneg (Pi.single 0 1)
    rw [basis_pair, dd] at nn
    change 0 ≤ d-r at nn
    have hh := mul_le_mul_of_nonneg_left (hub x) nn
    change (d-r)*mass x^2 ≤ (d-r)*(H*energy B x) at hh
    have a : 1 ≤ (d-r)*H := by
      apply (mul_le_mul_iff_left₀ he).mp
      nlinarith [upper.trans hh]
    have := (div_le_iff₀ hH).mpr a
    change r ≤ d - 1 / H
    linarith

def Feasible {n : ℕ} (B : Mat n) (r : ℝ) : Prop :=
  ∃ C : Mat n, C.PosSemidef ∧ (B - C).PosSemidef ∧
    (∀ i, C i i = (r : ℂ)) ∧ ∃ x : Vec n, x ≠ 0 ∧ C *ᵥ x = 0

private theorem feasible_interval {n : ℕ} [NeZero n] {B : Mat n} {rmax r : ℝ}
    (greatest : IsGreatest {r | Feasible B r} rmax) :
    Feasible B r ↔ 0 ≤ r ∧ r ≤ rmax := by
  constructor
  · intro hr
    refine ⟨?_, greatest.2 hr⟩
    obtain ⟨C, hC, _, diag, _, _, _⟩ := hr
    have h := hC.re_dotProduct_nonneg (Pi.single 0 1)
    rw [basis_pair, diag] at h
    change 0 ≤ r at h
    exact h
  · rintro ⟨h0, hmax⟩
    rcases eq_or_lt_of_le h0 with he | hp
    · obtain ⟨C, hC, hD, _, x, hx, _⟩ := greatest.1
      have hB : B.PosSemidef := by
        have hadd := hD.add hC
        rwa [sub_add_cancel] at hadd
      exact ⟨0, Matrix.PosSemidef.zero, by simpa using hB, by simp [← he],
        x, hx, by simp⟩
    · have hm : 0 < rmax := hp.trans_le hmax
      obtain ⟨C, hC, hD, hd, x, hx, hcx⟩ := greatest.1
      let t := r / rmax
      have ht : 0 ≤ t := div_nonneg h0 hm.le
      have ht1 : t ≤ 1 := (div_le_one hm).mpr hmax
      have htr : t * rmax = r := div_mul_cancel₀ _ hm.ne'
      refine ⟨(t : ℂ) • C, hC.smul (R := ℂ) (by exact_mod_cast ht), ?_, ?_, x, hx, ?_⟩
      · have hS : 0 ≤ ((1-t : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr ht1
        have h := hD.add (hC.smul hS)
        have e : B - (t : ℂ) • C = B - C + ((1-t : ℝ) : ℂ) • C := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_add_sub_cancel]
        rwa [e]
      · intro i
        change (t : ℂ) * C i i = (r : ℂ)
        rw [hd, ← Complex.ofReal_mul, htr]
      · rw [smul_mulVec, hcx, smul_zero]

/-- The feasible common diagonals form a closed interval, with explicit upper endpoint. -/
theorem defect_bound {n : ℕ} [NeZero n] (B : Mat n) (hB : B.PosDef)
    (d : ℝ) (diag : ∀ i, B i i = (d:ℂ)) :
    ∃ z : Vec n, phase z ∧ (∀ u, phase u → energy B⁻¹ u ≤ energy B⁻¹ z) ∧
      ∀ r : ℝ, Feasible B r ↔ 0 ≤ r ∧ r ≤ d - 1 / energy B⁻¹ z := by
  obtain ⟨z,hz,maximum,bound⟩ := greatest_diagonal B hB d diag
  exact ⟨z,hz,maximum,fun _ => feasible_interval bound⟩

end D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
