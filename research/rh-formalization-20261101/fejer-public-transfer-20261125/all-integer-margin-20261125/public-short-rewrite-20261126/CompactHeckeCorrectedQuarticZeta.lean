import CompactHeckeCompletionQuartic
import CompactHeckeCorrectedCompletion
import CompactHeckeWeylComplement
import CompactHeckeCompactZetaRoot

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module
open Submodule LevelPlaces.LevelForm

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A quantitative bound on finite evaluation minors of the actual lifts
is sufficient after an arbitrary local correction by the span of the short rows. -/
def CorrectedQuarticCompletionMinorsBound : Prop :=
  ∀ {P} (D : Data P) {n : ℕ} {y : Fin n → D.rows}, LinearIndependent ℂ y →
    (1 - 40 / D.b ^ 4) * D.rowDim ≤ n → ∀ {θ}, D.IsFitFamily θ →
    ∃ (k : ℕ) (z : Fin k → D.rows) (B η : ℝ) (f : ℕ → ℝ),
      LinearIndependent ℂ (Sum.elim y z) ∧ D.rowDim = n + k ∧
      (∀ a σ, (D.Θ 1 (z a)).normSqAt σ ≤ exp B) ∧
      (∀ U : Finset ℕ, ∑ l ∈ U, f l ≤ η) ∧
      (∀ ι : PrimePadicIso, ∀ j : ℂ →+* ℂ_[ι.1],
        ∃ (c : Matrix (Fin k) (Fin n) ℂ), ∃ r : StdClasses (levelOf (D.levelPlaces (θ ι).toTameChar).placeAt
          (D.lastResLevel (θ ι).toTameChar)) → Gf D.E (D.Y D.m),
        (∀ c, DoubleCoset.mk _ _ (r c) = c) ∧
        (∀ c, r c ∈ integralAbove (D.Y D.m) ι.1) ∧
        ∀ t : Fin k → StdClasses (levelOf (D.levelPlaces (θ ι).toTameChar).placeAt
          (D.lastResLevel (θ ι).toTameChar)) × WeylIndex (D.Y D.m) D.columnsY,
        ‖j (Matrix.of fun i b ↦ D.Θ (θ ι) (z b + ∑ a, c b a • y a)
          (r (t i).1) (t i).2).det‖ ≤ exp (f ι.1)) ∧
      k * B + 2 * η ≤ D.rowDim * D.b

/-- An independent short-row family of quartic rank satisfies the
covolume lower bound once its complementary minors obey the height budget. -/
lemma Data.integral_forms_long_of_corrected_quartic_completion
    (hcompletion : CorrectedQuarticCompletionMinorsBound)
    {P} {D : Data P} {n} {y : Fin n → D.rows} {δ V}
    (i : LinearIndependent ℂ y) (hn : (1 - 40 / D.b ^ 4) * D.rowDim ≤ n)
    (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ := by
  -- one twist `θ ι` for each `ι`, with the congruence bounds; the volumes do not vanish
  obtain ⟨⟨θ, o⟩, _, -, Z⟩ := exists_isFitFamily_product D, D.volume_iota_eq_prod_liftVolume
  obtain ⟨k,z,B,η,f,hz,hdim,hB,hf,hmat,hcost⟩ := hcompletion D i hn o
  have hlocal : ∀ ι : PrimePadicIso, ∀ j : ℂ →+* ℂ_[ι.1],
      ∃ (c : Matrix (Fin k) (Fin n) ℂ) (m : Matrix (Fin k) (Fin k) ℂ),
        exp (-f ι.1) ≤ ‖j m.det‖ ∧
        ∀ a, D.Θ (θ ι) ((∑ b, c a b • y b) + (∑ b, m a b • z b)) ∈ integralForms ⟨j⟩ := by
    intro ι j
    obtain ⟨c,r,hr,hrp,hm⟩ := hmat ι j
    let w (i : Fin k) := z i + ∑ a, c i a • y a
    have hw : LinearIndependent ℂ w := by
      apply Fintype.linearIndependent_iff.mpr
      intro q hq a
      let v : Fin n ⊕ Fin k → ℂ := Sum.elim (fun b ↦ ∑ i, q i * c i b) q
      have hsum : ∑ i, v i • Sum.elim y z i = 0 := by
        rw [Fintype.sum_sum_type]
        simp only [v, Sum.elim_inl, Sum.elim_inr]
        simp only [w, smul_add, smul_sum, Finset.sum_add_distrib, smul_smul] at hq
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm, add_comm]
        exact hq
      exact (Fintype.linearIndependent_iff.mp hz v hsum) (Sum.inr a)
    let C := span ℂ (Set.range w)
    let b : Basis (Fin k) ℂ C := Basis.span hw
    let u := D.Θ (θ ι) ∘ₗ C.subtype
    have hu : Function.Injective u := (by simp : Function.Injective (D.Θ (θ ι))).comp Subtype.val_injective
    have b_eval (i : Fin k) : ((b i : C) : D.rows) = w i := Basis.coe_span_apply hw i
    have u_eval (i : Fin k) : u (b i) = D.Θ (θ ι) (w i) := congrArg (D.Θ (θ ι)) (b_eval i)
    have hminor (t : Fin k → StdClasses (levelOf (D.levelPlaces (θ ι).toTameChar).placeAt
        (D.lastResLevel (θ ι).toTameChar)) × WeylIndex (D.Y D.m) D.columnsY) :
        ‖j ((Matrix.of fun i a ↦ u (b a) (r (t i).1) (t i).2).det)‖ ≤ exp (f ι.1) := by
      simp only [u_eval]
      apply hm t
    obtain ⟨m,hm',hmem⟩ :=
      exists_integral_recombination_of_class_minors (p := ι.1)
        (E := D.E) (n := D.Y D.m) (S := D.levelPlaces (θ ι).toTameChar)
        (H := D.lastResLevel (θ ι).toTameChar) (χ := D.lastLevelChar (θ ι).toTameChar)
        (κ := D.columnsY) (e := D.lastEntry D.m) (U := ↥C) (I := Fin k)
        ⟨j⟩ b u hu (r := r) hr hrp (f ι.1) (by intro t; exact hminor t)
    refine ⟨m * c, m, hm', fun a ↦ ?_⟩
    have hv : ((∑ i, m a i • b i : C) : D.rows) =
        (∑ i, (m * c) a i • y i) + ∑ i, m a i • z i := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, b_eval, w, smul_add, smul_sum,
        Finset.sum_add_distrib, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact add_comm _ _
    exact hv ▸ hmem a

  have hvolume : HeightLe (V + 2 * δ + D.rowDim * D.b)
      (fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist)) :=
    (D.heightLe_volume_rows_of_corrected_completion o hz hdim I hV hB f hf hlocal).mono
      (by linarith) (fun _ ↦ le_rfl)
  -- `(𝔷 θ / 𝔷 1)² (𝔷 1² / 𝔷 θ²) = 1`, heights add, and the height of `1` is `≥ 0`
  have formula : 0 ≤ 2 * (V + _ + _) + _ := ((((hvolume).pow 2).mul
    (heightLe_volume_ratio_sq o)).mono le_rfl (by simp [field]; simp [(Z _).1])).nonneg
  linarith [(by gcongr; exact D.le_of_hasLogBound : D.rowDim * D.b ≤
    D.rowDim * (D.logB * D.budget))]


lemma star_inequality_of_corrected_quartic_completion (hcompletion : CorrectedQuarticCompletionMinorsBound) {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le_quartic.elim fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  -- `d` is the dimension, `L = f a log⁴ b` the unit of error, `exp h` the bound per form
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < L)]
    simp
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight - D.m * D.remainder + L + 40 *
    D.x ^ 99 / D.b ^ 2 + 10 * log (1 + D.b ^ 4 / 10) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ := (integral_forms_long_of_corrected_quartic_completion hcompletion i big I short).trans_eq (by ring)
                    -- the missing dimensions are a share `40 / b⁴`, and the index is small
    _ ≤ d * h + 40 / D.b ^ 4 * d * (D.b ^ 2 * D.x ^ 99) + 2 *
      (5 * d * log (1 + D.b ^ 4 / 10) * D.budget) := by
      grw [crude, index, show d - n ≤ 40 / D.b ^ 4 * d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤
        D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  -- divide by `d`; `h_main` cancels
  calc D.m * D.remainder ≤ 4 * L + 40 * D.x ^ 99 / D.b ^ 2 + 10 * log (1 + D.b ^ 4 / 10) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound

/-- One-sided bound: for parameters N₀, d as in `Parameters` and 0 < ε < 1/100, the remainder
R_{N₀}(x) (`primeError`) is at most x^{8ε − 1/2} for all large x. -/
lemma eventually_primeError_le_rpow_of_corrected_quartic_completion (hcompletion : CorrectedQuarticCompletionMinorsBound) (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, _, _, l, e, H'⟩ W
  subst x; simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  -- move `log x₁` to a point `u` of the window where `R_{N₀} - (#tops / #thick) R₁ ≤ x ^ (-10⁶)`
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick + (primeError P.d P.N₀
      D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by simp [remainder_eq, tops,
      card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp
      (-(1e6 * D.logX)) := by grw [star_inequality_of_corrected_quartic_completion hcompletion, w]
    -- the first term is `f log⁵ b / (m #thick) ≤ φ(N₀) log⁶ b / √x`, and `log b = x ^ ε`
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

/-- Only the principal character of modulus 18480 is needed to prove the
right-half-plane nonvanishing of the Riemann zeta function. -/
theorem zeta_nonvanishing_right_of_half_of_corrected_quartic_completion (hcompletion : CorrectedQuarticCompletionMinorsBound) (ρ : ℂ) (hρ : 1 / 2 < ρ.re)
    (pole : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  intro hz
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have induced : entireL (1 : DirichletCharacter ℂ 18480) ρ = 0 := by
    rw [entireL,ite_eq_left rfl,LFunctionTrivChar₁,Function.update_of_ne pole,
      LFunctionTrivChar_eq_mul_riemannZeta pole,hz,mul_zero,mul_zero]
  refine entireL_ne_zero_of_primeError_le_compact (β := 8 * ε + 2⁻¹) (by grind)
    (show IsUnit (9239 : ZMod 18480) from .of_mul_eq_one 9239 (by
      change ((9239 : ℕ) : ZMod 18480) * ((9239 : ℕ) : ZMod 18480) = ((1 : ℕ) : ZMod 18480)
      rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff']))
    (fun d h ↦ ?_) ρ (by grind) _ induced
  let P := Parameters.mk 18480 d ⟨1,by norm_num⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff])
  exact ⟨⟨P.instHeegD.2,(P.coprime_N₁_d 0).coprime_mul_right⟩,
    eventually_primeError_le_rpow_of_corrected_quartic_completion hcompletion P (by grind)⟩

/-- The Riemann hypothesis through the zeta functional equation. -/
theorem riemannHypothesis_zeta_of_corrected_quartic_completion (hcompletion : CorrectedQuarticCompletionMinorsBound) : RiemannHypothesis := by
  intro s hz htr hs1
  have hs0 : s ≠ 0 := by
    intro he
    subst s
    simp [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro he
    obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
      apply htr
      exact ⟨n,by simpa [Nat.cast_succ,neg_mul] using hn⟩
  have hc : completedRiemannZeta s = 0 :=
    (mul_eq_zero.mp ((riemannZeta_def_of_ne_zero hs0).symm.trans hz)).resolve_right
      (inv_ne_zero hg)
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hz1 : riemannZeta (1-s) = 0 := by
    rw [riemannZeta_def_of_ne_zero hs1',completedRiemannZeta_one_sub,hc,zero_div]
  apply le_antisymm
  · exact le_of_not_gt (fun h => zeta_nonvanishing_right_of_half_of_corrected_quartic_completion hcompletion s h hs1 hz)
  · apply le_of_not_gt
    intro h
    have hv : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
    exact zeta_nonvanishing_right_of_half_of_corrected_quartic_completion hcompletion (1-s) hv (by simpa using hs0) hz1

#print axioms zeta_nonvanishing_right_of_half_of_corrected_quartic_completion
#print axioms riemannHypothesis_zeta_of_corrected_quartic_completion
