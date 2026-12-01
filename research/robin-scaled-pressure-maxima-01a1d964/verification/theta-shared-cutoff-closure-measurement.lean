-- Drop-in statement and proof for New.Endgame.OneSidedCriterion.
-- The Landau continuation and quadratic-twist identities use the Apache-2.0 grh-lean source.
-- https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src
-- License and attribution in trureturing: docs/reports/third-party/grh-lean/
-- Common cutoff: https://github.com/the-omega-institute/trureturing-requests/issues/764#issuecomment-7254640707
import D5.S3.Zeros.GRH
import D5.S3.Zeros.GRH.New.Endgame.PrimeError
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder

/-! # One-sided criterion using the theta shared cutoff -/

set_option autoImplicit false
set_option linter.mathlibStandardSet false

open Complex Filter Nat Real Set MeasureTheory Topology

set_option maxHeartbeats 4000000 in
-- The shared-cutoff argument and Landau continuation elaborate in one declaration.
/-- A one-sided prime-error bound for the prescribed twists implies that every character
at the original level is zero-free on the right of β. -/
lemma entireL_ne_zero_of_primeError_le_sharedCutoffClosureCandidate {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  suffices hSelect : ∃ d : Primes, d = a ∧ ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ),
      β ≤ s.re → |s.im| ≤ |ρ.im| → entireL (@quadTwist M ξ d _) s ≠ 0 by
    let ⟨d, e, hZ⟩ := hSelect
    use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landau (by bound)
      (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
      hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
      (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
      ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound
  have selectTwist {N : ℕ} [NeZero N] {β : ℝ} (Y : ℝ) {A : ZMod N}
      (hβ : 1 / 2 < β) (ha : IsUnit A)
      (H : ∀ d : Nat.Primes, d = A → d.1 % 8 = 7 ∧ N.Coprime d) :
      ∃ d : Nat.Primes, d = A ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
        β ≤ s.re → |s.im| ≤ Y → entireL (@quadTwist N ξ d _) s ≠ 0 :=
    open DirichletCharacter Finset ZMod LSeries in
    by
      classical
      obtain ⟨η, hη, hηSmall⟩ := exists_pos_mul_lt (lt_min one_pos (sub_pos.2 hβ)) 9
      have hηOne : 9 * η < 1 := hηSmall.trans_le (min_le_left _ _)
      have hStrip : 1 / 2 + 9 * η ≤ β := by
        have h := hηSmall.trans_le (min_le_right (1 : ℝ) (β - 1 / 2))
        linarith only [h]
      let α : ℝ := 1 - η / 2
      let σ : ℝ := 1 - η / 2 / 2
      have hα : 0 ≤ α := by dsimp [α]; linarith only [hηOne]
      have hασ : α < σ := by dsimp [α, σ]; linarith only [hη]
      have hσOne : σ < 1 := by dsimp [σ]; linarith only [hη]

      let K : Set ℂ := Set.Icc β 1 ×ℂ Set.Icc (-Y) Y
      have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
      have hKpos : ∀ s ∈ K, 0 < s.re := by
        intro s hs
        change s ∈ Set.Icc β 1 ×ℂ Set.Icc (-Y) Y at hs
        have hsβ : β ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
        linarith only [hβ, hsβ]
      choose γ hGamma using fun k : Fin 2 ↦ @exists_pos_le_norm_gaussianMellin k K hK hKpos
      choose G hThreeLines using three_lines_bound_of_LFunction_eq_zero
      choose C hMoment using fun k : Fin 2 ↦ sum_thetaTailIntegral_le k hη
      have hThreshold : ∀ᶠ X : ℕ in atTop, ∀ k : Fin 2, G k / (γ k) ^ 2 < (X : ℝ) ^ η :=
        Filter.eventually_all.mpr fun k ↦
          ((tendsto_rpow_atTop hη).eventually_gt_atTop (G k / (γ k) ^ 2)).natCast_atTop

      have hParity (ξ : DirichletCharacter ℂ N) :
          ∃ j : Fin 2, ξ.primitiveCharacter (-1) = -(-1) ^ j.1 := by
        simpa using! ξ.primitiveCharacter.even_or_odd.symm
      choose j hj using hParity
      let tails (ξ : DirichletCharacter ℂ N) (d : ℕ) (T : ℝ) : ℝ :=
        thetaTailIntegral (j ξ)
          (fun n ↦ ξ.primitiveCharacter n * (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ +
          thetaTailIntegral (j ξ) (fun n ↦
            (ξ.primitiveCharacter n * (ArithmeticFunction.moebius n : ℂ)) *
              (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹
      have tail_nonneg (k : Fin 2) (c : ℕ → ℂ) (r : ℝ) : 0 ≤ thetaTailIntegral k c r :=
        setIntegral_nonneg measurableSet_Ioi fun t _ ↦
          div_nonneg (norm_nonneg _) (Real.sqrt_nonneg t)
      have tails_nonneg (ξ : DirichletCharacter ℂ N) (d : ℕ) (T : ℝ) : 0 ≤ tails ξ d T :=
        add_nonneg (tail_nonneg ..) (tail_nonneg ..)
      let budget (d : ℕ) (T : ℝ) : ℝ := ∑ ξ : DirichletCharacter ℂ N, tails ξ d T
      let D : ℝ := ∑ ξ : DirichletCharacter ℂ N, (C (j ξ) + C (j ξ))
      have prefix_moment {X : ℕ} {T : ℝ} (hT : 0 < T) (hXT : (X : ℝ) ≤ T ^ 2) :
          (∑ d ∈ Finset.Ioc 0 X, budget d T) ≤ D * T ^ (2 + η) := by
        unfold budget D
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        unfold tails
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add
          (hMoment (j ξ) T hT X hXT (ξ.primitiveCharacter ·)
            (fun n ↦ ξ.primitiveCharacter.norm_le_one n))
          (hMoment (j ξ) T hT X hXT _ (norm_mul_moebius_le_one ξ.primitiveCharacter))

      let P (d : ℕ) : Prop := d.Prime ∧ (d : ZMod N) = A
      let S (X : ℕ) : Finset ℕ := (Finset.Ioc 0 X).filter P
      let coeff (d : ℕ) : ℂ := if P d then 1 else 0
      by_contra hfail

      -- At this cutoff, one zero forces a lower bound on the total contribution of d.
      have prime_budget {T : ℝ} (hT : 0 < T)
          (hLarge : ∀ k : Fin 2, G k / (γ k) ^ 2 < T ^ (2 * η))
          {d : ℕ} (hd : d.Prime) (hdA : (d : ZMod N) = A)
          (hdT : ((N * d : ℕ) : ℝ) ≤ T ^ 2) : T ^ (2 * η) ≤ budget d T := by
        let p : Nat.Primes := ⟨d, hd⟩
        let : Fact d.Prime := ⟨hd⟩
        let : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) hd.ne_zero⟩
        have hpA : p = A := hdA
        obtain ⟨hd8, hNd⟩ := H p hpA
        change d % 8 = 7 at hd8
        change N.Coprime d at hNd
        have hd₂ : d ≠ 2 := by omega
        have hbad : ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
            β ≤ s.re ∧ |s.im| ≤ Y ∧ entireL (@quadTwist N ξ p _) s = 0 := by
          by_contra hnone
          exact hfail ⟨p, hpA, fun ξ s hs hY hz ↦ hnone ⟨ξ, s, hs, hY, hz⟩⟩
        obtain ⟨ξ, s, hsβ, hsY, hz⟩ := hbad
        change entireL (quadTwist ξ d) s = 0 at hz
        have hs₁ : s.re < 1 := lt_of_not_ge fun hs ↦ entireL_ne_zero (quadTwist ξ d) hs hz
        have hs₀ : 0 < s.re := by linarith only [hβ, hsβ]
        have hsK : s ∈ K := by
          change s ∈ Set.Icc β 1 ×ℂ Set.Icc (-Y) Y
          exact Complex.mem_reProdIm.mpr ⟨⟨hsβ, hs₁.le⟩, abs_le.mp hsY⟩

        let f := ξ.conductor
        let ψ : DirichletCharacter ℂ f := ξ.primitiveCharacter
        let : NeZero f := ⟨ξ.conductor_ne_zero⟩
        let : NeZero (f * d) := ⟨Nat.mul_ne_zero (NeZero.ne f) hd.ne_zero⟩
        have hf : f ∣ N := ξ.conductor_dvd_level
        have hfd : f.Coprime d := hNd.of_dvd_left hf
        have hSource : quadTwist (ψ.changeLevel hf) d ≠ 1 := quadTwist_ne_one _ d hd₂ hNd
        have hTarget : quadTwist ψ d ≠ 1 := quadTwist_ne_one _ d hd₂ hfd
        have hlevel : f * d ∣ N * d := by
          simpa only [Nat.mul_comm d] using mul_dvd_mul_left d hf
        have htwist : quadTwist (ψ.changeLevel hf) d = (quadTwist ψ d).changeLevel hlevel := by
          simp [quadTwist, ← DirichletCharacter.changeLevel_trans]
        have hInduced : ψ.changeLevel hf = ξ := ξ.changeLevel_primitiveCharacter
        have hzero : (quadTwist ψ d).LFunction s = 0 := by
          rw [← hInduced, entireL, ite_eq_right hSource, htwist,
            DirichletCharacter.LFunction_changeLevel hlevel (quadTwist ψ d) (Or.inl hTarget)] at hz
          exact (mul_eq_zero.mp hz).resolve_right
            (prod_euler_factor_ne_zero (M := N * d) (quadTwist ψ d) hs₀.ne')
        have hq : ((f * d : ℕ) : ℝ) ≤ T ^ 2 := by
          have hfN : f ≤ N := Nat.le_of_dvd (NeZero.pos N) hf
          exact (show ((f * d : ℕ) : ℝ) ≤ ((N * d : ℕ) : ℝ) by
            exact_mod_cast Nat.mul_le_mul_right d hfN).trans hdT
        have hprimitive : (quadTwist ψ d).IsPrimitive := by
          have hψ : ψ.IsPrimitive := ξ.primitiveCharacter_isPrimitive
          have hUnit : quadTwist (1 : DirichletCharacter ℂ 1) d ≠ 1 :=
            quadTwist_ne_one _ d hd₂ (Nat.coprime_one_left d)
          have hConductor (B : DirichletCharacter ℂ (f * d)) :=
            (conductor_mul_dvd_lcm_conductor (quadTwist ψ d) B⁻¹).trans (Nat.lcm_dvd_mul ..)
          have hfDvd := hConductor (quadTwist 1 d)
          have hdDvd := hConductor (ψ.changeLevel ⟨d, rfl⟩)
          have hPrime := (@quadTwist 1 1 d _).conductor_dvd_level
          apply (quadTwist ψ d).conductor_dvd_level.antisymm
          have hCancel (A B : DirichletCharacter ℂ (f * d)) : A * B * A⁻¹ = B := by
            rw [mul_comm A B, mul_inv_cancel_right]
          simp_all [quadTwist, dvd_prime Fact.out, eq_one_iff_conductor_eq_one, conductor_inv,
            conductor_changeLevel, IsPrimitive]
          exact hfd.mul_dvd_of_dvd_of_dvd (hfd.dvd_mul_right.mp hfDvd)
            (hfd.symm.dvd_mul_right.mp hdDvd)
        have hpar : quadTwist ψ d (-1) = (-1) ^ (j ξ).1 := by
          have hp : ψ (-1) = -(-1) ^ (j ξ).1 := hj ξ
          clear * - hd8 hp
          simpa (disch := omega) [hp, legendreSym.at_neg_one, ↓ZMod.χ₄_nat_three_mod_four] using
            quadTwist_apply ψ d (-1)
        have hJacobi (n : ℕ+) :
            quadTwist ψ d n = ψ n * (jacobiSym (-(d : ℤ)) n : ℂ) :=
          quadTwist_eq_jacobi_of_mod_eight ψ hd8 n n.pos

        by_contra hSmall
        have hSingle : tails ξ d T ≤ budget d T :=
          Finset.single_le_sum (fun ξ' _ ↦ tails_nonneg ξ' d T) (Finset.mem_univ ξ)
        have hTails : tails ξ d T ≤ T ^ (2 * η) :=
          hSingle.trans (lt_of_not_ge hSmall).le
        have hActual : thetaTailIntegral (j ξ) (quadTwist ψ d ·) T⁻¹ +
            thetaTailIntegral (j ξ) (fun n ↦ quadTwist ψ d n *
              (ArithmeticFunction.moebius n : ℂ)) T⁻¹ ≤ T ^ (2 * η) := by
          change thetaTailIntegral (j ξ)
            (fun n ↦ ψ n * (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ +
            thetaTailIntegral (j ξ) (fun n ↦
              (ψ n * (ArithmeticFunction.moebius n : ℂ)) *
                (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ ≤ T ^ (2 * η) at hTails
          simpa [thetaTailIntegral, gaussianTheta, hJacobi, mul_right_comm] using hTails
        have hUpper := hThreeLines (j ξ) (η := η) (T := T) (χ := quadTwist ψ d) (s := s)
          hη hprimitive hTarget hpar hT hq hActual hzero (hStrip.trans hsβ) hs₁.le
        have hLower := (hGamma (j ξ)).2 s hsK
        have hSq := pow_le_pow_left₀ (hGamma (j ξ)).1.le hLower (2 : ℕ)
        have hStrict : G (j ξ) / T ^ (2 * η) < (γ (j ξ)) ^ 2 := by
          apply (div_lt_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
          simpa only [mul_comm] using
            (div_lt_iff₀ (pow_pos (hGamma (j ξ)).1 2)).mp (hLarge (j ξ))
        exact (not_lt_of_ge (hSq.trans hUpper)) hStrict

      have hCount : (fun X : ℕ ↦ ((S X).card : ℝ)) =O[atTop] fun X ↦ (X : ℝ) ^ α := by
        refine Asymptotics.IsBigO.of_bound (D * (N : ℝ) ^ α) ?_
        filter_upwards [hThreshold, Ioi_mem_atTop (0 : ℕ)] with X hLarge hX
        have hX₀ : 0 < (X : ℝ) := by exact_mod_cast (Set.mem_Ioi.mp hX)
        have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
        let T : ℝ := Real.sqrt ((N : ℝ) * (X : ℝ))
        have hT : 0 < T := Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le zero_lt_one hN₁) hX₀)
        have hT2 : T ^ 2 = (N : ℝ) * (X : ℝ) := Real.sq_sqrt (by positivity)
        have hXT : (X : ℝ) ≤ T ^ 2 := by
          rw [hT2]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hN₁ hX₀.le
        have hTpow (r : ℝ) : T ^ (2 * r) = ((N : ℝ) * (X : ℝ)) ^ r := by
          simpa only [Nat.cast_ofNat, hT2] using Real.rpow_natCast_mul hT.le 2 r
        have hLargeT (k : Fin 2) : G k / (γ k) ^ 2 < T ^ (2 * η) := by
          rw [hTpow η, ← hT2]
          exact (hLarge k).trans_le (Real.rpow_le_rpow hX₀.le hXT hη.le)
        have hWeighted : ((S X).card : ℝ) * T ^ (2 * η) ≤ D * T ^ (2 + η) := calc
          ((S X).card : ℝ) * T ^ (2 * η) = ∑ d ∈ S X, T ^ (2 * η) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ d ∈ S X, budget d T := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            obtain ⟨hdIoc, hdPrime, hdA⟩ := Finset.mem_filter.mp hd
            have hdX : d ≤ X := (Finset.mem_Ioc.mp hdIoc).2
            have hdT : ((N * d : ℕ) : ℝ) ≤ T ^ 2 := by
              rw [Nat.cast_mul, hT2]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdX) (Nat.cast_nonneg N)
            exact prime_budget hT hLargeT hdPrime hdA hdT
          _ ≤ ∑ d ∈ Finset.Ioc 0 X, budget d T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _) fun d _ _ ↦
              Finset.sum_nonneg fun ξ _ ↦ tails_nonneg ξ d T
          _ ≤ D * T ^ (2 + η) := prefix_moment hT hXT
        rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le α)]
        calc
          ((S X).card : ℝ) ≤ D * T ^ (2 + η) / T ^ (2 * η) :=
            (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr hWeighted
          _ = D * (N : ℝ) ^ α * (X : ℝ) ^ α := by
            rw [mul_div_assoc, ← Real.rpow_sub hT, show 2 + η - 2 * η = 2 * α by dsimp [α]; ring,
              hTpow, Real.mul_rpow (Nat.cast_nonneg N) hX₀.le, ← mul_assoc]

      have hCoeff (X : ℕ) : (∑ d ∈ Finset.Icc 1 X, ‖coeff d‖) = ((S X).card : ℝ) := by
        have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by
          ext d
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [hIcc]
        simp only [coeff, apply_ite norm, norm_one, norm_zero, S]
        exact Finset.sum_boole (R := ℝ) P _
      have hO : (fun X : ℕ ↦ ∑ d ∈ Finset.Icc 1 X, ‖coeff d‖) =O[atTop]
          fun X ↦ (X : ℝ) ^ α := by
        simpa only [hCoeff] using hCount
      have hsum : LSeriesSummable coeff (σ : ℂ) :=
        LSeriesSummable_of_sum_norm_bigO hO hα (by simpa only [Complex.ofReal_re] using hασ)
      have hσre : (σ : ℂ).re < (1 : ℂ).re := by
        simpa only [Complex.ofReal_re, Complex.one_re] using hσOne
      have habscissa : LSeries.abscissaOfAbsConv coeff < (1 : ℂ).re :=
        hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hσre)
      have hlog := LSeriesSummable_logMul_of_lt_re (f := coeff) (s := 1) habscissa
      exact ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
        (hlog.norm.of_norm_bounded (by
          simp +contextual [coeff, P, Set.indicator, LSeries.term, apply_ite, ite_and,
            ← Complex.natCast_log, ArithmeticFunction.vonMangoldt_apply_prime]))
  exact selectTwist |ρ.im| hβ ha (by grind)


-- The declaration dependencies match FrozenDependencies.lean and
-- CompiledAxioms.lean: types, opaque values, literals, constructors and recursor rules.
namespace ThetaSharedCutoffClosureMeasurement
open Lean Elab Command Meta

def oldName : Name := `entireL_ne_zero_of_primeError_le
def candidateName : Name := `entireL_ne_zero_of_primeError_le_sharedCutoffClosureCandidate
def rootName : Name := `riemannHypothesis

def literalTypes (expression : Expr) : Array Name := Id.run do
  let mut result := #[]
  if (expression.find? (· matches .lit (.natVal _))).isSome then
    result := result.push `Nat
  if (expression.find? (· matches .lit (.strVal _))).isSome then
    result := result.push `String
  return result

def deps (info : ConstantInfo) : Array Name :=
  let value := info.value? (allowOpaque := true)
  let direct := info.type.getUsedConstants ++
    (value.map Expr.getUsedConstants).getD #[]
  let literals := literalTypes info.type ++ (value.map literalTypes).getD #[]
  direct ++ literals ++ match info with
  | .inductInfo v => v.ctors.toArray
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray ++ v.rules.foldl (init := #[]) fun ds rule =>
      ds.push rule.ctor ++ rule.rhs.getUsedConstants ++ literalTypes rule.rhs
  | _ => #[]

def owner (env : Environment) (modules : Array Name) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => modules[idx.toNat]!
  | none => env.mainModule

def isProject (m : Name) : Bool := m.getRoot == `D5

structure Closure where
  project : Array (Name × Name)
  boundary : Array (Name × Name)
  incoming : NameSet

-- Inspect every edge out of a reached D5 declaration. The imported module DAG
-- is checked below to ensure external modules cannot return to D5.
def walk (env : Environment) (modules : Array Name) (kernel : Lean.Kernel.Environment)
    (substitute : Bool) : IO Closure := do
  let mut pending : Array (Name × Name) := #[(Name.anonymous, rootName)]
  let mut seen : NameSet := {}
  let mut project := #[]
  let mut boundary := #[]
  let mut incoming : NameSet := {}
  while !pending.isEmpty do
    let (parent, target) := pending.back!
    pending := pending.pop
    if target == oldName then
      incoming := incoming.insert parent
    let n := if substitute && target == oldName then candidateName else target
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n
      | throw <| IO.userError s!"Missing constant on edge {parent} -> {target} (resolved {n})"
    let m := owner env modules n
    if !isProject m then
      boundary := boundary.push (n, m)
      continue
    if info.isTheorem && (info.value? (allowOpaque := true)).isNone then
      throw <| IO.userError s!"Missing theorem value on edge {parent} -> {n}"
    project := project.push (n, m)
    for dependency in deps info do
      pending := pending.push (n, dependency)
  return ⟨project, boundary, incoming⟩

def render (entries : Array (Name × Name)) : Array String :=
  (entries.map fun (n, m) => s!"{m}\t{n}").qsort (· < ·)

def names (ns : NameSet) : Array String :=
  (ns.toArray.map Name.toString).qsort (· < ·)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let modules := env.allImportedModuleNames
  for root in #[rootName, oldName, candidateName] do
    let some info := kernel.find? root | throwError "Missing checked declaration {root}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing checked value of {root}"
    logInfo m!"CLOSURE_DECL {root} owner={owner env modules root} valueConstants={value.getUsedConstants.size}"
    if value.getUsedConstants.isEmpty then
      throwError "Unexpected empty value dependencies of {root}"
    if root == rootName then
      logInfo m!"RH_DIRECT_VALUE {value.getUsedConstants}"
  let original := (kernel.find? oldName).get!
  let candidate := (kernel.find? candidateName).get!
  unless original.levelParams == candidate.levelParams do
    throwError "Different universe parameter lists"
  let sameType ← liftTermElabM <| withTransparency .all <| isDefEq original.type candidate.type
  unless sameType do
    throwError "Candidate type is not definitionally equal to original"
  logInfo m!"CLOSURE_TYPE_DEFEQ true structuralEquality={original.type == candidate.type} levels={original.levelParams}"
  let mut externalModules : Nat := 0
  for i in [:modules.size] do
    let m := modules[i]!
    if !isProject m then
      externalModules := externalModules + 1
      let data := env.header.moduleData[i]!
      for imp in data.imports do
        if isProject imp.module then
          throwError "External module {m} imports project module {imp.module}"
  logInfo m!"CLOSURE_EXTERNAL_IMPORTS_CHECKED {externalModules}"
  let actual ← liftIO <| walk env modules kernel false
  let counterfactual ← liftIO <| walk env modules kernel true
  unless actual.project.any (fun (n, _) => n == oldName) &&
      counterfactual.project.any (fun (n, _) => n == candidateName) &&
      !(counterfactual.project.any (fun (n, _) => n == oldName)) &&
      !actual.incoming.isEmpty && names actual.incoming == names counterfactual.incoming do
    throwError "Substituted edge not reached as expected actual={names actual.incoming} cf={names counterfactual.incoming}"
  unless !(actual.project.any (fun (_, m) => m == env.mainModule)) do
    throwError "Actual path unexpectedly reaches scratch declarations"
  let base := "/Users/macstudio/omega/research/rh-formalization-20261101/robin-scaled-pressure-maxima-01a1d964/verification/theta-shared-cutoff-closure"
  let result := Json.mkObj [
    ("actual", toJson (render actual.project)),
    ("counterfactual", toJson (render counterfactual.project)),
    ("actual_external_boundary", toJson (render actual.boundary)),
    ("counterfactual_external_boundary", toJson (render counterfactual.boundary)),
    ("actual_incoming_parents", toJson (names actual.incoming)),
    ("counterfactual_incoming_parents", toJson (names counterfactual.incoming)),
    ("external_modules_checked_for_project_imports", toJson externalModules),
    ("type_defeq", toJson sameType),
    ("type_structural_eq", toJson (original.type == candidate.type)),
    ("scratch_module", toJson env.mainModule.toString)]
  liftIO <| IO.FS.writeFile (base ++ "-sets.json") (result.pretty ++ "\n")
  logInfo m!"CLOSURE_MEASURED actual={actual.project.size} counterfactual={counterfactual.project.size} incoming={names actual.incoming} external-boundaries={actual.boundary.size},{counterfactual.boundary.size}"

end ThetaSharedCutoffClosureMeasurement

#print axioms riemannHypothesis
#print axioms entireL_ne_zero_of_primeError_le_sharedCutoffClosureCandidate
