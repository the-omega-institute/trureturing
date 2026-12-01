/- GID: D5/S3/Arith/DiophantineApproximation/FiniteRectangleCircleCover
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/FiniteRectangleCircleCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A missed finite rectangular circle window forces a bounded simultaneous integer resonance. -/
module

public import D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference
public import Mathlib.Tactic

/-!
Source proposal. The triangular lattice, its integral dual coordinates, and the
endpoint argument are adapted from the preserved 2026-11-12 rectangle draft.
The successive shortest-projection estimate gives resonance bounds with constant 3.
-/

public section

open Module Set Matrix WithLp
open scoped RealInnerProductSpace

namespace D5.S3.Arith.DiophantineApproximation.FiniteRectangleCircleCover

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev standard : Basis (Fin 3) ℝ E :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Coordinates in the domain are ordered `(b,d,a)`. -/
private noncomputable def rectangleEquiv (N M theta phi w : ℝ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hw : w ≠ 0) : E ≃ₗ[ℝ] E where
  toFun z := toLp 2 ![z 0 / N, z 1 / M, (z 0 * theta + z 1 * phi - z 2) / w]
  invFun z := toLp 2 ![N * z 0, M * z 1, N * z 0 * theta + M * z 1 * phi - w * z 2]
  left_inv z := by
    ext i
    fin_cases i <;> dsimp <;> field_simp [hN, hM, hw] <;> ring
  right_inv z := by
    ext i
    fin_cases i <;> dsimp <;> field_simp [hN, hM, hw] <;> ring
  map_add' z u := by
    ext i
    fin_cases i <;> dsimp <;> ring
  map_smul' c z := by
    ext i
    fin_cases i <;> dsimp <;> ring

private noncomputable def rectangleBasis (N M theta phi w : ℝ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hw : w ≠ 0) : Basis (Fin 3) ℝ E :=
  standard.map (rectangleEquiv N M theta phi w hN hM hw)

/-- Reading the actual integral coordinates of a lattice point. -/
private theorem rectangle_point (N M theta phi w : ℝ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hw : w ≠ 0) {v : E}
    (hv : v ∈ Submodule.span ℤ
      (Set.range (rectangleBasis N M theta phi w hN hM hw))) :
    ∃ b d a : ℤ, v = toLp 2 ![(b : ℝ) / N, (d : ℝ) / M,
      ((b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ)) / w] := by
  classical
  let g := rectangleBasis N M theta phi w hN hM hw
  let e := rectangleEquiv N M theta phi w hN hM hw
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  have hstandard : (∑ i, (z i : ℝ) • standard i) = toLp 2 (fun i => (z i : ℝ)) := by
    simpa [standard] using standard.sum_repr (toLp 2 (fun i => (z i : ℝ)))
  have hsum : (∑ i, z i • g i) = e (toLp 2 (fun i => (z i : ℝ))) := by
    rw [← hstandard, map_sum]
    simp only [map_smul, g, rectangleBasis, e, Basis.map_apply, Int.cast_smul_eq_zsmul]
  refine ⟨z 0, z 1, z 2, ?_⟩
  exact hz.symm.trans hsum

/-- Each integral-dual vector has the precise triangular integer parametrization.
Only the direction used by the inverse theorem is asserted. -/
private theorem dual_coordinates (N M theta phi w : ℝ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hw : w ≠ 0) {y : E}
    (hy : y ∈ (innerₗ E).dualSubmodule
      (Submodule.span ℤ (Set.range (rectangleBasis N M theta phi w hN hM hw)))) :
    ∃ h k ell : ℤ,
      y 0 = N * ((k : ℝ) - (h : ℝ) * theta) ∧
      y 1 = M * ((ell : ℝ) - (h : ℝ) * phi) ∧ y 2 = w * (h : ℝ) := by
  classical
  let g := rectangleBasis N M theta phi w hN hM hw
  have hg0 : g 0 = toLp 2 ![1 / N, 0, theta / w] := by
    ext i
    fin_cases i <;> simp [g, rectangleBasis, rectangleEquiv, standard,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hg1 : g 1 = toLp 2 ![0, 1 / M, phi / w] := by
    ext i
    fin_cases i <;> simp [g, rectangleBasis, rectangleEquiv, standard,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hg2 : g 2 = toLp 2 ![0, 0, -1 / w] := by
    ext i
    fin_cases i <;> simp [g, rectangleBasis, rectangleEquiv, standard,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hip (a b c : ℝ) : inner ℝ y (toLp 2 ![a, b, c]) =
      y 0 * a + y 1 * b + y 2 * c := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] <;> ring
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hy (g 0) (Submodule.subset_span ⟨0, rfl⟩))
  obtain ⟨ell, hell⟩ := Submodule.mem_one.mp (hy (g 1) (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hy (g 2) (Submodule.subset_span ⟨2, rfl⟩))
  have hk' : (k : ℝ) = y 0 / N + y 2 * theta / w := by
    calc
      _ = inner ℝ y (g 0) := hk
      _ = _ := by rw [hg0, hip]; ring
  have hell' : (ell : ℝ) = y 1 / M + y 2 * phi / w := by
    calc
      _ = inner ℝ y (g 1) := hell
      _ = _ := by rw [hg1, hip]; ring
  have hm' : (m : ℝ) * w = -y 2 := by
    apply (eq_div_iff hw).mp
    calc
      (m : ℝ) = inner ℝ y (g 2) := hm
      _ = -y 2 / w := by rw [hg2, hip]; ring
  let h : ℤ := -m
  have hy2 : y 2 = w * (h : ℝ) := by
    dsimp only [h]
    push_cast
    nlinarith [hm']
  have hk'' : (k : ℝ) = y 0 / N + (h : ℝ) * theta := by
    rw [hk', hy2]
    field_simp [hw] <;> ring
  have hell'' : (ell : ℝ) = y 1 / M + (h : ℝ) * phi := by
    rw [hell', hy2]
    field_simp [hw] <;> ring
  refine ⟨h, k, ell, ?_, ?_, hy2⟩
  · have hh := (eq_div_iff hN).mp
      (show (k : ℝ) - (h : ℝ) * theta = y 0 / N by linarith)
    nlinarith [hh]
  · have hh := (eq_div_iff hM).mp
      (show (ell : ℝ) - (h : ℝ) * phi = y 1 / M by linarith)
    nlinarith [hh]

/-- A missed open circle interval in an actual finite, closed integer rectangle forces
a simultaneous resonance. No irrationality or additional nonresonance premise is needed. -/
theorem finite_rectangle_inverse (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (theta phi t w : ℝ) (hw : 0 < w ∧ w < 1)
    (hmiss : ¬ ∃ b d : ℕ, ∃ a : ℤ,
      N ≤ b ∧ b ≤ 2 * N ∧ M ≤ d ∧ d ≤ 2 * M ∧
      t < (b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ) ∧
      (b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ) < t + w) :
    ∃ h : ℤ, 1 ≤ h ∧ (h : ℝ) ≤ 3 / w ∧ ∃ a c : ℤ,
      |(h : ℝ) * theta - (a : ℝ)| ≤ 3 / (N : ℝ) ∧
      |(h : ℝ) * phi - (c : ℝ)| ≤ 3 / (M : ℝ) := by
  classical
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hMr : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNp : 0 < (N : ℝ) := by linarith
  have hMp : 0 < (M : ℝ) := by linarith
  let g := rectangleBasis (N : ℝ) (M : ℝ) theta phi w hNp.ne' hMp.ne' hw.1.ne'
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range g)
  letI : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range g)))
  letI : IsZLattice ℝ L := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range g)))
  by_contra hnone
  have hdual : ∀ y ∈ (innerₗ E).dualSubmodule L, y ≠ 0 → (3 : ℝ) ≤ ‖y‖ := by
    intro y hy hy0
    by_contra hge
    have hshort : ‖y‖ < 3 := lt_of_not_ge hge
    have hcoord (i : Fin 3) : |y i| < 3 := by
      exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i) hshort
    obtain ⟨h, k, ell, hyx, hyy, hyz⟩ :=
      dual_coordinates (N : ℝ) (M : ℝ) theta phi w hNp.ne' hMp.ne' hw.1.ne' hy
    have hh0 : h ≠ 0 := by
      intro hh
      have hx : y 0 = (N : ℝ) * (k : ℝ) := by simpa [hh] using hyx
      have hy' : y 1 = (M : ℝ) * (ell : ℝ) := by simpa [hh] using hyy
      have hk : k = 0 := by
        have hsmall : |(k : ℝ)| < 1 := by
          have hc := hcoord 0
          rw [hx, abs_mul, abs_of_pos hNp] at hc
          by_contra hnot
          have hone : (1 : ℝ) ≤ |(k : ℝ)| := le_of_not_gt hnot
          have hmul := mul_le_mul_of_nonneg_left hone hNp.le
          linarith
        have hsmall' : |k| < (1 : ℤ) := by exact_mod_cast hsmall
        exact Int.abs_lt_one_iff.mp hsmall'
      have hell : ell = 0 := by
        have hsmall : |(ell : ℝ)| < 1 := by
          have hc := hcoord 1
          rw [hy', abs_mul, abs_of_pos hMp] at hc
          by_contra hnot
          have hone : (1 : ℝ) ≤ |(ell : ℝ)| := le_of_not_gt hnot
          have hmul := mul_le_mul_of_nonneg_left hone hMp.le
          linarith
        have hsmall' : |ell| < (1 : ℤ) := by exact_mod_cast hsmall
        exact Int.abs_lt_one_iff.mp hsmall'
      apply hy0
      ext i
      fin_cases i
      · simp [hx, hk]
      · simp [hy', hell]
      · simp [hyz, hh]
    have htheta : |(h : ℝ) * theta - (k : ℝ)| ≤ 3 / (N : ℝ) := by
      apply (le_div_iff₀ hNp).mpr
      calc
        _ = |y 0| := by rw [hyx, abs_mul, abs_of_pos hNp, abs_sub_comm]; ring
        _ ≤ 3 := (hcoord 0).le
    have hphi : |(h : ℝ) * phi - (ell : ℝ)| ≤ 3 / (M : ℝ) := by
      apply (le_div_iff₀ hMp).mpr
      calc
        _ = |y 1| := by rw [hyy, abs_mul, abs_of_pos hMp, abs_sub_comm]; ring
        _ ≤ 3 := (hcoord 1).le
    have hhbound : |(h : ℝ)| ≤ 3 / w := by
      apply (le_div_iff₀ hw.1).mpr
      calc
        _ = |y 2| := by rw [hyz, abs_mul, abs_of_pos hw.1]; ring
        _ ≤ 3 := (hcoord 2).le
    apply hnone
    by_cases hhpos : 0 < h
    · refine ⟨h, by omega, ?_, k, ell, htheta, hphi⟩
      simpa only [abs_of_nonneg (by exact_mod_cast hhpos.le : (0 : ℝ) ≤ (h : ℝ))]
        using hhbound
    · have hhneg : h < 0 := by omega
      refine ⟨-h, by omega, ?_, -k, -ell, ?_, ?_⟩
      · simpa only [Int.cast_neg,
          abs_of_nonpos (by exact_mod_cast hhneg.le : (h : ℝ) ≤ 0)] using hhbound
      · simpa only [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using htheta
      · simpa only [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using hphi
  let x : E := toLp 2 ![3 / 2, 3 / 2, (t + w / 2) / w]
  obtain ⟨v, hvL, hvdist⟩ :=
    D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference.exists_sub_norm_mul_sq_le
      L 3 (by norm_num) hdual x
  have hdist : ‖x - v‖ < (1 / 2 : ℝ) := by
    have hsquare : (‖x - v‖ * 3) ^ 2 < (3 / 2 : ℝ) ^ 2 :=
      hvdist.trans_lt (by norm_num)
    have hscaled : ‖x - v‖ * 3 < (3 / 2 : ℝ) :=
      (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsquare
    linarith only [hscaled]
  have hcoord (i : Fin 3) : |x i - v i| < (1 / 2 : ℝ) := by
    exact lt_of_le_of_lt
      (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - v) i) hdist
  obtain ⟨b, d, a, hv⟩ :=
    rectangle_point (N : ℝ) (M : ℝ) theta phi w hNp.ne' hMp.ne' hw.1.ne' hvL
  have hbclose : |(3 / 2 : ℝ) - (b : ℝ) / (N : ℝ)| < 1 / 2 := by
    simpa only [x, hv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hcoord 0
  have hdclose : |(3 / 2 : ℝ) - (d : ℝ) / (M : ℝ)| < 1 / 2 := by
    simpa only [x, hv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hcoord 1
  have hzclose : |(t + w / 2) / w -
      ((b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ)) / w| < 1 / 2 := by
    simpa only [x, hv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] using hcoord 2
  have hbfrac : 1 < (b : ℝ) / (N : ℝ) ∧ (b : ℝ) / (N : ℝ) < 2 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hbclose
    constructor <;> linarith
  have hdfrac : 1 < (d : ℝ) / (M : ℝ) ∧ (d : ℝ) / (M : ℝ) < 2 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hdclose
    constructor <;> linarith
  have hbN : (N : ℝ) < (b : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hNp).mp hbfrac.1
  have hb2N : (b : ℝ) < 2 * (N : ℝ) := (div_lt_iff₀ hNp).mp hbfrac.2
  have hdM : (M : ℝ) < (d : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hMp).mp hdfrac.1
  have hd2M : (d : ℝ) < 2 * (M : ℝ) := (div_lt_iff₀ hMp).mp hdfrac.2
  have hbpos : (0 : ℤ) < b := by exact_mod_cast (lt_trans hNp hbN)
  have hdpos : (0 : ℤ) < d := by exact_mod_cast (lt_trans hMp hdM)
  have hbn : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hbpos.le)
  have hdn : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hdpos.le)
  have hmid : (t + w / 2) / w = t / w + 1 / 2 := by field_simp [hw.1.ne'] <;> ring
  have hend : (t + w) / w = t / w + 1 := by field_simp [hw.1.ne'] <;> ring
  obtain ⟨hzlo, hzhi⟩ := abs_lt.mp hzclose
  rw [hmid] at hzlo hzhi
  have hzlo' : t / w < ((b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ)) / w := by linarith
  have hzhi' : ((b : ℝ) * theta + (d : ℝ) * phi - (a : ℝ)) / w < (t + w) / w := by
    rw [hend]
    linarith
  have hzlo'' := (div_lt_div_iff_of_pos_right hw.1).mp hzlo'
  have hzhi'' := (div_lt_div_iff_of_pos_right hw.1).mp hzhi'
  apply hmiss
  refine ⟨b.toNat, d.toNat, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hreal : (N : ℝ) ≤ (b.toNat : ℝ) := by rw [hbn]; exact hbN.le
    exact_mod_cast hreal
  · have hreal : (b.toNat : ℝ) ≤ 2 * (N : ℝ) := by rw [hbn]; exact hb2N.le
    exact_mod_cast hreal
  · have hreal : (M : ℝ) ≤ (d.toNat : ℝ) := by rw [hdn]; exact hdM.le
    exact_mod_cast hreal
  · have hreal : (d.toNat : ℝ) ≤ 2 * (M : ℝ) := by rw [hdn]; exact hd2M.le
    exact_mod_cast hreal
  · simpa only [hbn, hdn] using hzlo''
  · simpa only [hbn, hdn] using hzhi''

end D5.S3.Arith.DiophantineApproximation.FiniteRectangleCircleCover
