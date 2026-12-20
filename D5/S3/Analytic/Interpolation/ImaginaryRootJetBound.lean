/- GID: D5/S3/Analytic/Interpolation/ImaginaryRootJetBound
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/ImaginaryRootJetBound
   mirror-E: none(waiver:analytic-residual-jet-bound)
   anchors: []
   utility: none
   digest: Finite-window residual-to-jet bounds for imaginary-root factorizations. -/

module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Imaginary-root residual bounds on a closed real window -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped BigOperators ContDiff Nat Topology

noncomputable section

namespace D5.S3.Analytic.Interpolation.ImaginaryRootJetBound

@[expose] def rootOperator (I : Set ℝ) (omega : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  derivWithin f I - (Complex.I * omega) • f

@[expose] def rootPrefix (I : Set ℝ) : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], f => f
  | omega :: ws, f => rootPrefix I ws (rootOperator I omega f)

private lemma phase_norm (omega s : ℝ) :
    ‖Complex.exp (-(Complex.I * (omega : ℂ)) * (s : ℂ))‖ = 1 := by
  have he : -(Complex.I * (omega : ℂ)) * (s : ℂ) =
      Complex.I * ((-omega * s : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal]

private lemma gauge_hasDerivAt (omega x : ℝ) (f : ℝ → ℂ) (d : ℂ)
    (hd : HasDerivAt f d x) :
    HasDerivAt (fun s : ℝ =>
      Complex.exp (-(Complex.I * (omega : ℂ)) * (s : ℂ)) * f s)
      (Complex.exp (-(Complex.I * (omega : ℂ)) * (x : ℂ)) *
        (d - Complex.I * (omega : ℂ) * f x)) x := by
  have he := ((hasDerivAt_id x).ofReal_comp.const_mul
    (-(Complex.I * (omega : ℂ)))).cexp
  convert he.mul hd using 1
  · rfl
  · simp only [id_eq, Complex.ofReal_one, mul_one]
    ring

private lemma signed_mem (T u sigma : ℝ) (hs : sigma = 1 ∨ sigma = -1)
    (hu : u ∈ Icc 0 T) : sigma * u ∈ Icc (-T) T := by
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, one_mul] <;>
    constructor <;> linarith [hu.1, hu.2]

private lemma signed_interior (T u sigma : ℝ) (hT : 0 < T)
    (hs : sigma = 1 ∨ sigma = -1) (hu : u ∈ Ico 0 T) :
    Icc (-T) T ∈ nhds (sigma * u) := by
  apply Icc_mem_nhds
  · rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, one_mul] <;>
      linarith [hu.1, hu.2]
  · rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, one_mul] <;>
      linarith [hu.1, hu.2]

private lemma phase_removal_comparison
    (T omega sigma : ℝ) (hT : 0 < T) (hs : sigma = 1 ∨ sigma = -1)
    (f : ℝ → ℂ) (hf : ContDiffOn ℝ 1 f (Icc (-T) T))
    (P P' : ℝ → ℝ) (hP : ∀ u, HasDerivAt P (P' u) u)
    (hzero : ‖f 0‖ ≤ P 0)
    (hbound : ∀ u ∈ Ico 0 T,
      ‖rootOperator (Icc (-T) T) omega f (sigma * u)‖ ≤ P' u) :
    ∀ u ∈ Icc 0 T, ‖f (sigma * u)‖ ≤ P u := by
  let F : ℝ → ℂ := fun u =>
    Complex.exp (-(Complex.I * (omega : ℂ)) * ((sigma * u : ℝ) : ℂ)) *
      f (sigma * u)
  have hsabs : |sigma| = 1 := by rcases hs with rfl | rfl <;> simp
  have hphase (u : ℝ) : ‖F u‖ = ‖f (sigma * u)‖ := by
    simp only [F, norm_mul, phase_norm, one_mul]
  have hcont : ContinuousOn F (Icc 0 T) := by
    apply ContinuousOn.mul
    · have hc : Continuous (fun u : ℝ =>
          Complex.exp (-(Complex.I * (omega : ℂ)) * ((sigma * u : ℝ) : ℂ))) := by
        apply continuous_iff_continuousAt.mpr
        intro u
        simpa only [id_eq] using
          ((((hasDerivAt_id u).const_mul sigma).ofReal_comp.const_mul
            (-(Complex.I * (omega : ℂ)))).cexp.continuousAt)
      exact hc.continuousOn
    · exact hf.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        (fun u hu => signed_mem T u sigma hs hu)
  let F' : ℝ → ℂ := fun u => sigma •
    (Complex.exp (-(Complex.I * (omega : ℂ)) * ((sigma * u : ℝ) : ℂ)) *
      rootOperator (Icc (-T) T) omega f (sigma * u))
  have hderiv : ∀ u ∈ Ico 0 T, HasDerivWithinAt F (F' u) (Ici u) u := by
    intro u hu
    have hn := signed_interior T u sigma hT hs hu
    have hd : HasDerivAt f (derivWithin f (Icc (-T) T) (sigma * u))
        (sigma * u) := by
      rw [derivWithin_of_mem_nhds hn]
      exact (hf.contDiffAt hn).differentiableAt_one.hasDerivAt
    have hg := (gauge_hasDerivAt omega (sigma * u) f _ hd).scomp u
      ((hasDerivAt_id u).const_mul sigma)
    simpa only [F, F', Function.comp_def, rootOperator, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_one] using hg.hasDerivWithinAt
  have hb : ∀ u ∈ Ico 0 T, ‖F' u‖ ≤ P' u := by
    intro u hu
    simpa only [F', norm_smul, Real.norm_eq_abs, hsabs, one_mul,
      norm_mul, phase_norm] using hbound u hu
  have hz : ‖F 0‖ ≤ P 0 := by simpa only [hphase, mul_zero] using hzero
  intro u hu
  rw [← hphase]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv hz hP hb hu

private lemma rootOperator_smooth
    (T omega : ℝ) (n : ℕ) (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ (n + 1) f (Icc (-T) T)) :
    ContDiffOn ℝ n (rootOperator (Icc (-T) T) omega f) (Icc (-T) T) := by
  exact (hf.derivWithin (uniqueDiffOn_Icc (by linarith)) (by simp)).sub
    ((hf.of_le (by simp)).const_smul (Complex.I * (omega : ℂ)))

private def jetEnvelope (B : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B ^ (k - j) * a j

private lemma jetEnvelope_zero (B : ℝ) (a : ℕ → ℝ) : jetEnvelope B a 0 = a 0 := by
  simp [jetEnvelope]

private lemma jetEnvelope_step (B : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    jetEnvelope B (fun j => a (j + 1) + B * a j) k = jetEnvelope B a (k + 1) := by
  unfold jetEnvelope
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hsecond :
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * B ^ (k - j) * (B * a j)) =
      B ^ (k + 1) * a 0 +
        ∑ j ∈ Finset.range (k + 1),
          (k.choose (j + 1) : ℝ) * B ^ (k - j) * a (j + 1) := by
    rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
    have hsum : (∑ j ∈ Finset.range k,
        (k.choose (j + 1) : ℝ) * B ^ (k - (j + 1)) * (B * a (j + 1))) =
        ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℝ) * B ^ (k - j) * a (j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k - j = k - (j + 1) + 1 by omega, pow_succ]
      ring
    rw [hsum, pow_succ]
    ring
  rw [hsecond, Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  ring

private lemma jetEnvelope_mono (B : ℝ) (a b : ℕ → ℝ) (k : ℕ)
    (hB : 0 ≤ B) (hab : ∀ j ≤ k, a j ≤ b j) :
    jetEnvelope B a k ≤ jetEnvelope B b k := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (hab j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _))

private lemma rootOperator_jet
    (T omega B : ℝ) (n j : ℕ) (hT : 0 < T) (hj : j ≤ n)
    (f : ℝ → ℂ) (hf : ContDiffOn ℝ (n + 1) f (Icc (-T) T))
    (hroot : |omega| ≤ B) :
    ‖iteratedDerivWithin j (rootOperator (Icc (-T) T) omega f) (Icc (-T) T) 0‖ ≤
      ‖iteratedDerivWithin (j + 1) f (Icc (-T) T) 0‖ +
        B * ‖iteratedDerivWithin j f (Icc (-T) T) 0‖ := by
  have hI : UniqueDiffOn ℝ (Icc (-T) T) := uniqueDiffOn_Icc (by linarith)
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hfj : ContDiffOn ℝ j f (Icc (-T) T) := hf.of_le (by exact_mod_cast Nat.le_add_right_of_le hj)
  have hdf : ContDiffOn ℝ j (derivWithin f (Icc (-T) T)) (Icc (-T) T) :=
    hf.derivWithin hI (by exact_mod_cast Nat.add_le_add_right hj 1)
  change ‖iteratedDerivWithin j
    (derivWithin f (Icc (-T) T) - fun y => (Complex.I * (omega : ℂ)) • f y)
    (Icc (-T) T) 0‖ ≤ _
  rw [iteratedDerivWithin_sub hzero hI (hdf 0 hzero)
    ((hfj.const_smul (Complex.I * (omega : ℂ))) 0 hzero),
    iteratedDerivWithin_fun_const_smul_field, ← iteratedDerivWithin_succ']
  calc
    _ ≤ ‖iteratedDerivWithin (j + 1) f (Icc (-T) T) 0‖ +
        ‖(Complex.I * (omega : ℂ)) • iteratedDerivWithin j f (Icc (-T) T) 0‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul]
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right hroot
          (norm_nonneg (iteratedDerivWithin j f (Icc (-T) T) 0)))

private lemma factorial_monomial_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ (k + 1) / ((k + 1)! : ℝ))
      (x ^ k / (k ! : ℝ)) x := by
  have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  convert ((hasDerivAt_id x).pow (k + 1)).div_const (((k + 1)! : ℕ) : ℝ) using 1
  · rfl
  · simp only [Nat.add_sub_cancel, id_eq, mul_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

private def primitiveEnvelope (n : ℕ) (a : ℕ → ℝ) (rho c u : ℝ) : ℝ :=
  c + (∑ k ∈ Finset.range n, u ^ (k + 1) / ((k + 1)! : ℝ) * a k) +
    rho * u ^ (n + 1) / ((n + 1)! : ℝ)

private lemma primitiveEnvelope_deriv (n : ℕ) (a : ℕ → ℝ) (rho c x : ℝ) :
    HasDerivAt (primitiveEnvelope n a rho c)
      ((∑ k ∈ Finset.range n, x ^ k / (k ! : ℝ) * a k) +
        rho * x ^ n / (n ! : ℝ)) x := by
  have hs := HasDerivAt.fun_sum (u := Finset.range n)
    (fun k _ => (factorial_monomial_deriv k x).mul_const (a k))
  convert ((hasDerivAt_const x c).add hs).add
    ((factorial_monomial_deriv n x).const_mul rho) using 1 <;>
    simp [primitiveEnvelope, funext_iff, mul_div_assoc]

private lemma residual_within_bound
    (T B rho : ℝ) (hT : 0 < T) (w : List ℝ) (h : ℝ → ℂ)
    (hsmooth : ContDiffOn ℝ w.length h (Icc (-T) T))
    (hroots : ∀ omega ∈ w, |omega| ≤ B)
    (hres : ∀ s ∈ Icc (-T) T, ‖rootPrefix (Icc (-T) T) w h s‖ ≤ rho) :
    ∀ t ∈ Icc (-T) T,
      ‖h t‖ ≤
        (∑ k ∈ Finset.range w.length, |t| ^ k / (k ! : ℝ) *
          jetEnvelope B (fun j => ‖iteratedDerivWithin j h (Icc (-T) T) 0‖) k) +
        rho * |t| ^ w.length / (w.length ! : ℝ) := by
  induction w generalizing h with
  | nil =>
      intro t ht
      simpa [rootPrefix] using hres t ht
  | cons omega ws ih =>
      let g := rootOperator (Icc (-T) T) omega h
      let a : ℕ → ℝ := fun j => ‖iteratedDerivWithin j h (Icc (-T) T) 0‖
      have hroot : |omega| ≤ B := hroots omega (by simp)
      have hB : 0 ≤ B := (abs_nonneg omega).trans hroot
      have hg : ContDiffOn ℝ ws.length g (Icc (-T) T) := by
        apply rootOperator_smooth T omega ws.length hT h
        simpa using hsmooth
      have hgBound := ih g hg (fun z hz => hroots z (by simp [hz])) hres
      have hjet (k : ℕ) (hk : k < ws.length) :
          jetEnvelope B (fun j => ‖iteratedDerivWithin j g (Icc (-T) T) 0‖) k ≤
          jetEnvelope B a (k + 1) := by
        rw [← jetEnvelope_step]
        apply jetEnvelope_mono B _ _ k hB
        intro j hj
        exact rootOperator_jet T omega B ws.length j hT
          (hj.trans (Nat.le_of_lt hk)) h (by simpa using hsmooth) hroot
      have hsign (sigma : ℝ) (hs : sigma = 1 ∨ sigma = -1) :
          ∀ u ∈ Icc 0 T, ‖h (sigma * u)‖ ≤
            primitiveEnvelope ws.length (fun k => jetEnvelope B a (k + 1))
              rho ‖h 0‖ u := by
        apply phase_removal_comparison T omega sigma hT hs h
          (hsmooth.of_le (by simp)) _ _
          (primitiveEnvelope_deriv ws.length _ rho ‖h 0‖)
        · simp [primitiveEnvelope]
        · intro u hu
          have hm := hgBound (sigma * u)
            (signed_mem T u sigma hs ⟨hu.1, hu.2.le⟩)
          have ha : |sigma * u| = u := by
            rcases hs with rfl | rfl <;> simp [abs_of_nonneg hu.1]
          simp only [ha] at hm
          apply hm.trans
          refine add_le_add ?_ (le_refl _)
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_left (hjet k (Finset.mem_range.mp hk))
          exact div_nonneg (pow_nonneg hu.1 _) (Nat.cast_nonneg _)
      intro t ht
      have htAbs : |t| ∈ Icc 0 T := ⟨abs_nonneg t, abs_le.mpr ht⟩
      have hm : ‖h t‖ ≤ primitiveEnvelope ws.length
          (fun k => jetEnvelope B a (k + 1)) rho ‖h 0‖ |t| := by
        by_cases ht0 : 0 ≤ t
        · simpa [abs_of_nonneg ht0] using hsign 1 (Or.inl rfl) |t| htAbs
        · simpa [abs_of_nonpos (le_of_not_ge ht0)] using
            hsign (-1) (Or.inr rfl) |t| htAbs
      convert hm using 1
      simp only [List.length_cons, primitiveEnvelope, Finset.sum_range_succ',
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        jetEnvelope_zero, a, iteratedDerivWithin_zero]
      ring

/-- An ordered imaginary-root residual controls a function by its ordinary initial jets.
The smoothness hypothesis is local to the closed window. -/
theorem factored_residual_jet_bound
    (T B ρ : ℝ) (w : List ℝ) (h : ℝ → ℂ)
    (hsmooth : ContDiffOn ℝ w.length h (Icc (-T) T))
    (hroots : ∀ omega ∈ w, |omega| ≤ B)
    (hres : ∀ s ∈ Icc (-T) T, ‖rootPrefix (Icc (-T) T) w h s‖ ≤ ρ)
    :
    ∀ t ∈ Icc (-T) T,
      ‖h t‖ ≤
        (∑ k ∈ Finset.range w.length,
          |t| ^ k / (k ! : ℝ) *
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * B ^ (k - j) * ‖iteratedDeriv j h 0‖)) +
          ρ * |t| ^ w.length / (w.length ! : ℝ) := by
  intro t ht
  by_cases hT : 0 < T
  · have hI : UniqueDiffOn ℝ (Icc (-T) T) := uniqueDiffOn_Icc (by linarith)
    have hn : Icc (-T) T ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hT
    have hm := residual_within_bound T B ρ hT w h hsmooth hroots hres t ht
    apply hm.trans_eq
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    unfold jetEnvelope
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ w.length := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
      (Nat.le_of_lt (Finset.mem_range.mp hk))
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hI
      ((hsmooth.contDiffAt hn).of_le (by exact_mod_cast hjn)) (mem_of_mem_nhds hn)]
  · have hT0 : T = 0 := by linarith [ht.1, ht.2]
    subst T
    have ht0 : t = 0 := by simpa using ht
    subst t
    cases w with
    | nil => simpa [rootPrefix] using hres 0 (by simp)
    | cons omega ws => simp [Finset.sum_range_succ', Nat.factorial_zero]


end D5.S3.Analytic.Interpolation.ImaginaryRootJetBound
