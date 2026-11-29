/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The spherical moment inequality yields the universal chordal reconstruction bound. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeFit
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative

/-! # The König–Lewis–Lin chordal reconstruction bound -/

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

universe u v

variable {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Finite V]

/-- A dimension-dependent spherical moment bound transfers to chordal reconstruction
via an optimal conserved dual field. -/
theorem reconstruction_le_of_spherical_bound {d : ℕ} (hd : 2 ≤ d)
    (hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1)
    (C : ℝ)
    (hbound : ∀ (I : Type v) [Fintype I] (u : I → Fin d → ℝ) (ν : I → ℝ),
      (∀ i, 0 ≤ ν i) → (∀ i, dot (u i) (u i) = 1) →
      (∑ i, ν i)^2 ≤ (d : ℝ) →
      (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1 →
      (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤ C) :
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ C := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let I := {p : V × V // G.Adj p.1 p.2}
  let : Fintype I := Fintype.ofFinite I
  let s : I → V := fun i => i.val.1
  let t : I → V := fun i => i.val.2
  let D : (V → X) →ₗ[ℝ] (I → X) :=
    { toFun := fun a i => a (s i) - a (t i)
      map_add' := by intros; ext i; simp; abel
      map_smul' := by intros; ext i; simp [smul_sub] }
  let x : I → X := fun i => g (s i) (t i)
  obtain ⟨a, φ, hmass, hbal, hnorm⟩ := exists_best_approximation_dual D x
  have htri' (v w z : V) (hvw : G.Adj v w) (hwz : G.Adj w z) (hvz : G.Adj v z) :
      ‖g v w + g w z - g v z‖ ≤ 1 := by
    simpa [hrev v z hvz, sub_eq_add_neg] using htri v w z hvw hwz hvz
  obtain ⟨u, ν, R, hν, hu, hR, h0, h2, htrace⟩ :=
    exists_spherical_trace hd hdX hG g hrev htri' s t (fun i => i.property) φ hmass hbal
  have htrace' : (∑ i, φ i (x i)) ≤ ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| := by
    change (∑ i, φ i (g (s i) (t i))) ≤ _
    rw [htrace]
    apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_assoc (ν i * ν j)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν i) (hν j))
    change R i j * dot (u i) (u j) ≤ _
    calc
      _ ≤ |R i j * dot (u i) (u j)| := le_abs_self _
      _ = |R i j| * |dot (u i) (u j)| := abs_mul _ _
      _ ≤ 1 * |dot (u i) (u j)| := mul_le_mul_of_nonneg_right (hR i j) (abs_nonneg _)
      _ = _ := one_mul _
  have hfit : ‖x - D a‖ ≤ C := by
    rw [hnorm]
    exact htrace'.trans (hbound I u ν hν hu h0 h2)
  refine ⟨-a, fun v w hvw => ?_⟩
  let i : I := ⟨(v,w), hvw⟩
  have hi := (norm_le_pi_norm (x - D a) i).trans hfit
  change ‖g v w - (a v - a w)‖ ≤ C at hi
  convert hi using 2
  simp
  abel

/-- Every admissible gain in a real normed space of dimension at least two
admits a vertex potential with residual bounded by the König–Lewis–Lin constant. -/
theorem kll_chordal_reconstruction_le {d : ℕ} (hd : 2 ≤ d)
    (hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ kllBound d := by
  apply reconstruction_le_of_spherical_bound hd hdX hG g hrev htri (kllBound d)
  intro I _ u ν hν hu h0 h2
  exact spherical_bound hd u ν hν hu h0 h2

/-- The upper bound in dimension two is exactly four thirds. -/
theorem kll_chordal_dim_two_le (hdX : Module.finrank ℝ X = 2)
    {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ 4 / 3 := by
  have hk : kllBound 2 = 4 / 3 := by
    unfold kllBound
    norm_num
  simpa only [hk] using kll_chordal_reconstruction_le (by decide) hdX hG g hrev htri


/-- The explicit Seidel margin improves chordal reconstruction in every nonsquare
or even-square dimension in the indicated range. -/
theorem kll_chordal_gap_nonsquare_or_even_square {d : ℕ} (hd : 4 ≤ d)
    (b : Bool)
    (hnonsq : b = false → ¬ IsSquare (d + 2))
    (heven : b = true → ∃ q : ℕ, Even q ∧ q ^ 2 = d + 2)
    (hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    0 < seidelGap d b ∧
      ∃ p : V → X, ∀ x y, G.Adj x y →
        ‖g x y + p x - p y‖ ≤ kllBound d - seidelGap d b := by
  refine ⟨seidelGap_pos hd b, ?_⟩
  apply reconstruction_le_of_spherical_bound (by omega) hdX hG g hrev htri _
  intro I _ u ν hν hu h0 h2
  exact spherical_gap_nonsquare_or_even_square hd b hnonsq heven u ν hν hu h0 h2


/-- Away from the two exceptional small dimensions, one explicit coefficient
bounds the dimension-dependent reconstruction gap from below. -/
theorem kll_chordal_gap_of_four_le_ne_seven {d : ℕ} (hd : 4 ≤ d) (hseven : d ≠ 7)
    (hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤
        kllBound d - 1 / ((2 : ℝ) ^ 100 * (Real.sqrt ((d : ℝ) + 2)) ^ 7) := by
  let δ : ℝ := 1 / ((2 : ℝ) ^ 100 * (Real.sqrt ((d : ℝ) + 2)) ^ 7)
  have hfit (b : Bool) (hn : b = false → ¬ IsSquare (d + 2))
      (he : b = true → ∃ q : ℕ, Even q ∧ q ^ 2 = d + 2) :
      ∃ p : V → X, ∀ x y, G.Adj x y →
        ‖g x y + p x - p y‖ ≤ kllBound d - δ := by
    obtain ⟨_, p, hp⟩ :=
      kll_chordal_gap_nonsquare_or_even_square hd b hn he hdX hG g hrev htri
    exact ⟨p, fun x y hxy => (hp x y hxy).trans
      (sub_le_sub_left (seidelGap_uniform_rate hd b) _)⟩
  by_cases hs : IsSquare (d + 2)
  · obtain ⟨q, hq2⟩ := hs
    have hq2' : q ^ 2 = d + 2 := by simpa [pow_two] using hq2.symm
    have hqlo : 2 < q := by nlinarith
    by_cases he : Even q
    · exact hfit true (by simp) (fun _ => ⟨q, he, hq2'⟩)
    have hq5 : 5 ≤ q := by
      by_contra! hsmall
      have hcases : q = 3 ∨ q = 4 := by omega
      rcases hcases with rfl | rfl
      · norm_num at hq2'
        omega
      · exact he (by decide)
    have hdim : q^2 - 2 = d := by omega
    obtain ⟨p, hp⟩ := kll_chordal_gap_odd_square hq5 (hdim.symm ▸ hdX) hG g hrev htri
    have hqc : Real.sqrt ((d : ℝ) + 2) = (q : ℝ) := by
      rw [show (d : ℝ) + 2 = (q : ℝ)^2 by exact_mod_cast hq2'.symm,
        Real.sqrt_sq (Nat.cast_nonneg q)]
    have hδ : δ ≤ 1 / ((2 : ℝ)^42 * (q : ℝ)^7) := by
      dsimp only [δ]
      rw [hqc]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [hdim] at hp
    exact ⟨p, fun x y hxy => (hp x y hxy).trans (sub_le_sub_left hδ _)⟩
  · exact hfit false (fun _ => hs) (by simp)



/-- The dimension-seven reconstruction margin holds in every real norm and on
every finite chordal graph. -/
theorem kll_chordal_gap_dim_seven (hdX : Module.finrank ℝ X = 7)
    {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤ 5/2 - 1/(4800 : ℝ)^2 :=
  dim_seven_gap_of_frame_fit hdX hG g hrev htri
    (fun v hv hoff hframe f hfrev hcurl =>
      exists_seven_frame_chordal_fit hG v hv hoff hframe f hfrev hcurl)

private theorem kll_three_parameters :
    kllBound 3 = Real.goldenRatio ∧
      (1 : ℝ) ≤ Real.goldenRatio ∧ Real.goldenRatio ≤ 2 ∧
      (1 / 100 : ℝ) ≤ min (kllA 3) (min (kllC 3) 1) := by
  have hs : kllS 3 ^ 2 = 1 / 5 := by
    unfold kllS
    norm_num [inv_pow, Real.sq_sqrt]
  have hs0 := (kllS_pos 3).le
  have hs1 : kllS 3 ≤ 1 / 2 := by
    apply (sq_le_sq₀ hs0 (by norm_num)).mp
    rw [hs]
    norm_num
  have hc : (4 / 9 : ℝ) ≤ kllC 3 := by
    rw [kllC]
    have hb : 0 < 2 * kllS 3 * (1 + kllS 3)^2 := by
      have hp := kllS_pos 3
      positivity
    rw [← one_div]
    apply (le_div_iff₀ hb).2
    have hm : 2 * kllS 3 * (1 + kllS 3)^2 ≤ 1 * ((3 / 2 : ℝ)^2) := by
      apply mul_le_mul (show 2*kllS 3 ≤ 1 by linarith)
        ((sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith))
        (sq_nonneg _) (by norm_num)
    linarith only [hm]
  have ha : (1 / 100 : ℝ) ≤ kllA 3 := by
    unfold kllA
    have hs' : (1 / 5 : ℝ) ≤ (1 + 2 * kllS 3) * (kllS 3)^2 +
        3 / ((((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 4)) := by
      rw [hs]
      linarith
    have hp := mul_le_mul hc hs' (by norm_num) (kllC_pos 3).le
    simp only [Nat.cast_ofNat] at hp ⊢
    nlinarith only [hp]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 3 := by
    constructor
    · rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    · rw [Real.sqrt_le_iff]
      norm_num
  refine ⟨?_, ?_, ?_, le_min ha (le_min (by linarith) (by norm_num))⟩
  · unfold kllBound Real.goldenRatio
    norm_num
    ring
  · unfold Real.goldenRatio
    linarith only [hsqrt.1]
  · unfold Real.goldenRatio
    linarith only [hsqrt.2]

/-- The explicit rational dimension-three margin holds uniformly for all real
normed spaces and all finite chordal graphs. -/
theorem kll_chordal_gap_dim_three (hdX : Module.finrank ℝ X = 3)
    {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → X) (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤ (1 + Real.sqrt 5)/2 - 1/(10 : ℝ)^75 := by
  obtain ⟨hK, hφlo, hφhi, hm⟩ := kll_three_parameters
  let C : ℝ := Real.goldenRatio * (1 - 1/100000)
  let r : ℝ := 1/2000000
  let ρ : ℝ := min (r / 4) (1 / 100)
  let η : ℝ := (min ((ρ / 200)^2) (1 / 10000))^3 / 8
  have hC : 0 ≤ C := mul_nonneg (by linarith) (by norm_num)
  have hCk : C < kllBound 3 := by
    rw [hK]
    exact mul_lt_of_lt_one_right (by linarith) (by norm_num)
  have hs : C * (1 + 2*r) * (1/(1-2*r)) ≤ (kllBound 3 + C)/2 := by
    rw [hK]
    norm_num [C, r]
    linarith only [hφlo]
  have hρ : 0 < ρ := by norm_num [ρ, r, min_def]
  have hη : 0 < η := by norm_num [η, ρ, r, min_def]
  have hh : (1 : ℝ) / 10^75 ≤ (kllBound 3 - C)/2 := by
    rw [hK]
    unfold C
    linarith only [hφlo]
  have htol : (1 : ℝ) / 10^75 ≤
      (min (kllA 3) (min (kllC 3) 1)) *
      (min (min (η * (min (r / 48) (1 / 48)) / 19)
        ((min (r / 48) (1 / 48))^2 / 6)) (1 / 2)) := by
    let e := min (min (η * (min (r / 48) (1 / 48)) / 19)
        ((min (r / 48) (1 / 48))^2 / 6)) (1 / 2)
    change _ ≤ _ * e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (show 0 ≤ e by norm_num [e, η, ρ, r, min_def]))
    norm_num [e, η, ρ, r, min_def]
  simpa only [hK, Real.goldenRatio] using
    dim_three_gap_of_frame_fit C hC hCk (r := r) (η := η) (by norm_num [r])
      (by norm_num [r]) hη hs (@dim_three_clustered_mass_quantitative ρ hρ) three_unit_frame_fit (1/(10 : ℝ)^75) hh htol
      hdX hG g hrev htri

/-- The universal coefficient 10⁻⁷⁵ bounds the reconstruction gap from below
after division by the seventh power of the square root of the dimension plus two. -/
theorem kll_chordal_gap_omega_d_neg_seven_halves {d : ℕ} (h3 : 3 ≤ d)
    (hd : Module.finrank ℝ X = d) {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤ kllBound d -
        (1 / (10 : ℝ)^75) / (Real.sqrt ((d : ℝ)+2))^7 := by
  let c : ℝ := 1 / (10 : ℝ)^75
  have hc : 0 < c := by positivity
  have hq : 1 ≤ Real.sqrt ((d : ℝ)+2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hp : 1 ≤ (Real.sqrt ((d : ℝ)+2))^7 := one_le_pow₀ hq
  have hm₁ : c / (Real.sqrt ((d : ℝ)+2))^7 ≤ c := div_le_self hc.le hp
  have hn : c ≤ 1 / (2 : ℝ)^100 := by norm_num [c]
  by_cases hthree : d = 3
  · rw [hthree] at hd hm₁ ⊢
    have hK : kllBound 3 = (1 + Real.sqrt 5)/2 := kll_three_parameters.1
    obtain ⟨p, hfit⟩ := kll_chordal_gap_dim_three hd hG g hrev htri
    exact ⟨p, fun x y hxy => (hfit x y hxy).trans
      (hK ▸ sub_le_sub_left hm₁ _)⟩
  by_cases hseven : d = 7
  · rw [hseven] at hd hm₁ ⊢
    have hK : kllBound 7 = (5/2 : ℝ) := by norm_num [kllBound]
    have hm₇ : c / (Real.sqrt ((7 : ℝ)+2))^7 ≤ 1/(4800 : ℝ)^2 :=
      hm₁.trans (hn.trans (by norm_num))
    obtain ⟨p, hfit⟩ := kll_chordal_gap_dim_seven hd hG g hrev htri
    exact ⟨p, fun x y hxy => (hfit x y hxy).trans
      (hK ▸ sub_le_sub_left hm₇ _)⟩
  have h4 : 4 ≤ d := by omega
  obtain ⟨p, hfit⟩ := kll_chordal_gap_of_four_le_ne_seven h4 hseven hd hG g hrev htri
  refine ⟨p, fun x y hxy => (hfit x y hxy).trans (sub_le_sub_left ?_ _)⟩
  rw [show (1 : ℝ) / (2^100 * (Real.sqrt ((d:ℝ)+2))^7) =
      (1 / (2:ℝ)^100) / (Real.sqrt ((d:ℝ)+2))^7 by rw [div_div]]
  exact div_le_div_of_nonneg_right hn (by positivity)

/-- In every dimension at least three, one positive margin works simultaneously
for all real norms, graphs and admissible gains of the required type. -/
theorem kll_chordal_strict_gap_all_dim_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [FiniteDimensional ℝ X] [Finite V], Module.finrank ℝ X = d →
      ∀ {G : SimpleGraph V}, G.IsChordal → ∀ g : V → V → X,
      (∀ x y, G.Adj x y → g y x = -g x y) →
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        ‖g x y + g y z + g z x‖ ≤ 1) →
      ∃ p : V → X, ∀ x y, G.Adj x y →
        ‖g x y + p x - p y‖ ≤ kllBound d - δ := by
  refine ⟨(1/(10 : ℝ)^75) / (Real.sqrt ((d:ℝ)+2))^7, by positivity, ?_⟩
  intro X V _ _ _ _ hdX G hG g hrev htri
  exact kll_chordal_gap_omega_d_neg_seven_halves hd hdX hG g hrev htri

end KLLChordalGap
