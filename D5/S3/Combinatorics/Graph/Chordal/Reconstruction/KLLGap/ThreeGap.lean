/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeGap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An icosahedral frame gap transfers to every three-dimensional norm. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameTransfer
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeStability

/-! # The spherical transfer in dimension three -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private abbrev Coordinates := Fin 3 → ℝ

private theorem dot_smul_left₃ (c : ℝ) (x y : Coordinates) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem dot_smul_right₃ (c : ℝ) (x y : Coordinates) :
    dot x (c • y) = c * dot x y := by
  rw [show dot x (c • y) = dot (c • y) x by simp [dot, mul_comm], dot_smul_left₃]
  simp [dot, mul_comm]

private theorem dot_sum_right₃ {J : Type*} [Fintype J] (x : Coordinates) (y : J → Coordinates) :
    dot x (∑ j, y j) = ∑ j, dot x (y j) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  exact sum_comm

private theorem dim_three_frame_cover (v : Fin 6 → Coordinates)
    (hf : ∀ x : Coordinates, (∑ j, dot x (v j) • v j) = (2 : ℝ) • x)
    (x : Coordinates) :
    ∃ j, Real.sqrt (dot x x) ≤ 2 * |dot (v j) x| := by
  obtain ⟨j, _, h⟩ := exists_max_image univ (fun j : Fin 6 => |dot (v j) x|) univ_nonempty
  refine ⟨j, ?_⟩
  have he := congrArg (dot x) (hf x)
  simp only [dot_sum_right₃, dot_smul_right₃, ← pow_two] at he
  have hpoint (k : Fin 6) : dot x (v k)^2 ≤ dot (v j) x ^ 2 := by
    have hk := h k (mem_univ _)
    rw [show dot (v k) x = dot x (v k) by simp [dot, mul_comm]] at hk
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hk
  have hs := sum_le_sum (s := univ) (fun k _ => hpoint k)
  rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hxx : 0 ≤ dot x x := sum_nonneg fun _ _ => mul_self_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hxx, mul_pow, sq_abs]
  norm_num at hs
  nlinarith only [hs, sq_nonneg (dot (v j) x)]

universe u v

/-- A uniform bound strictly below the spherical value for an exact icosahedral
frame gives a chordal margin in every three-dimensional norm from the trace tolerance. -/
theorem dim_three_gap_of_frame_fit (C : ℝ) (hC : 0 ≤ C) (hCK : C < kllBound 3)
    {r η : ℝ} (hr : 0 < r) (hr₄ : r ≤ 1 / 8) (hη : 0 < η)
    (hscale : C * (1 + 2*r) * (1 / (1 - 2*r)) ≤ (kllBound 3 + C) / 2)
    (hclusters : ∀ {I : Type v} [Fintype I] (u : I → Coordinates) (τ : I → ℝ),
      (∀ i, 0 ≤ τ i) → (∑ i, τ i = 1) → (∀ i, dot (u i) (u i) = 1) →
      (∀ i, ∑ j, τ j * (dot (u i) (u j)) ^ 2 ≤ 1 / 2) →
      ∀ (e : ℝ), e ≤ η / 18 →
      (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e →
      ∃ w : Fin 6 → Coordinates,
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ z : Coordinates, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) ∧
        (∑ i ∈ univ.filter (fun i => ∀ j, min (r / 4) (1 / 100) ≤ dist (u i) (w j) ∧
          min (r / 4) (1 / 100) ≤ dist (u i) (-w j)), τ i) ≤ 19 * e / η)
    (hfit : ∀ {V : Type v} [Finite V] {G : SimpleGraph V}, G.IsChordal →
      ∀ (w : Fin 6 → Coordinates),
      (∀ j, dot (w j) (w j) = 1) →
      (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) →
      (∀ z, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) →
      ∀ (g : V → V → Coordinates),
      (∀ x y, G.Adj x y → g y x = -g x y) →
      (∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        |dot (w j) (g x y + g y z - g x z)| ≤ 1) →
      ∃ a : V → Coordinates, ∀ j x y, G.Adj x y →
        |dot (w j) (g x y + a x - a y)| ≤ C) :
    ∀ (δ : ℝ), δ ≤ (kllBound 3 - C) / 2 →
      δ ≤ (min (kllA 3) (min (kllC 3) 1)) *
        (min (min (η * (min (r / 48) (1 / 48)) / 19) ((min (r / 48) (1 / 48))^2 / 6)) (1 / 2)) →
      ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [FiniteDimensional ℝ X] [Finite V], Module.finrank ℝ X = 3 →
      ∀ {G : SimpleGraph V}, G.IsChordal → ∀ (g : V → V → X),
      (∀ x y, G.Adj x y → g y x = -g x y) →
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖g x y + g y z + g z x‖ ≤ 1) →
      ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ kllBound 3 - (δ : ℝ) := by
  classical
  let K := kllBound 3
  have hK : 0 < K := hC.trans_lt hCK
  let U := (K + C) / 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hden : 0 < 1 - 2*r := by linarith
  let a₀ := min (η * (min (r / 48) (1 / 48)) / 19) ((min (r / 48) (1 / 48))^2 / 6)
  have ha₀ : 0 < a₀ := by
    have ht : 0 < min (r / 48) (1 / 48) := lt_min (by positivity) (by norm_num)
    exact lt_min (by positivity) (by positivity)
  intro δ hδU' hδe
  let e := min a₀ (1 / 2)
  have he : 0 < e := lt_min ha₀ (by norm_num)
  have he₁ : e ≤ 1/2 := min_le_right _ _
  let m := min (kllA 3) (min (kllC 3) 1)
  have hm : 0 < m := lt_min (kllA_pos _) (lt_min (kllC_pos _) zero_lt_one)
  have hA : m ≤ kllA 3 := min_le_left _ _
  have hH : m ≤ kllC 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hQ : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδU : δ ≤ K-U := by
    dsimp [K, U]
    linarith only [hδU']
  intro X V _ _ _ _ hdX G hG g hrev htri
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
  obtain ⟨a, f, hmass, hbal, hnorm⟩ := exists_best_approximation_dual D x
  have hgood : ‖x - D a‖ ≤ K - (δ : ℝ) := by
    by_contra! hbig
    have htri' (i j k : V) (hij : G.Adj i j) (hjk : G.Adj j k) (hik : G.Adj i k) :
        ‖g i j + g j k - g i k‖ ≤ 1 := by
      simpa [hrev i k hik, sub_eq_add_neg] using htri i j k hij hjk hik
    obtain ⟨u, ν, R, hν, hu, hR, h0, h2, htrace, n, p, rad, pot, hn, hrad, hνrad,
      hrad₂, hparseval, hpot, hRval, hprojected, hp⟩ := exists_spherical_trace_data
        (by decide) hdX hG g hrev htri' s t (fun i => i.property) f hmass hbal
    let S := ∑ i, ν i
    have hS₀ : 0 ≤ S := sum_nonneg fun i _ => hν i
    have hmajor : (∑ i, f i (x i)) ≤ ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| := by
      change (∑ i, f i (g (s i) (t i))) ≤ _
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
    let H := ∑ i, ∑ j, ν i * ν j * H4 3 (dot (u i) (u j))
    let Q := ∑ i, ∑ j, ν i * ν j * kllQ 3 |dot (u i) (u j)|
    have hH₀ : 0 ≤ H := harmonic_nonneg u ν hu
    have hQ₀ : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hν i) (hν j))
        (kllQ_nonneg 3 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j)))
    have hA₀ : 0 ≤ kllA 3 * (3-S^2) :=
      mul_nonneg (kllA_pos _).le (sub_nonneg.mpr (by simpa using h0))
    have hB₀ : 0 ≤ kllB 3 * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) :=
      mul_nonneg (kllB_pos (d := 3) (by decide)).le (sub_nonneg.mpr h2)
    have hHC₀ : 0 ≤ kllC 3 * H := mul_nonneg (kllC_pos _).le hH₀
    have hslack := spherical_slack_with_harmonic (d := 3) u ν
    change kllA 3 * (3-S^2) +
      kllB 3 * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) +
      Q + kllC 3 * H = K - ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| at hslack
    rw [hnorm] at hbig
    have hz : K - (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) < (δ : ℝ) := by
      linarith only [hbig, hmajor]
    have hA' : kllA 3 * (3-S^2) < (δ : ℝ) := by
      linarith only [hA₀, hB₀, hQ₀, hHC₀, hslack, hz]
    have hH' : kllC 3 * H < (δ : ℝ) := by
      linarith only [hA₀, hB₀, hQ₀, hHC₀, hslack, hz]
    have hQ' : Q < (δ : ℝ) := by
      linarith only [hA₀, hB₀, hQ₀, hHC₀, hslack, hz]
    have hnear : 3 - S^2 ≤ e := by
      have hh := mul_le_mul_of_nonneg_right hA he.le
      by_contra! hn
      exact (not_lt_of_ge ((hδe.trans hh).trans (mul_lt_mul_of_pos_left hn (kllA_pos 3)).le)) hA'
    have hS₁ : 1 ≤ S := (sq_le_sq₀ zero_le_one hS₀).mp (by nlinarith only [hnear, he₁])
    have hSpos : 0 < S := zero_lt_one.trans_le hS₁
    have hHcap : H ≤ e := by
      have hh := mul_le_mul_of_nonneg_right hH he.le
      by_contra! hn
      exact (not_lt_of_ge ((hδe.trans hh).trans (mul_lt_mul_of_pos_left hn (kllC_pos 3)).le)) hH'
    have hQcap : Q ≤ e := by
      have hh := mul_le_mul_of_nonneg_right hQ he.le
      simpa only [one_mul] using hQ'.le.trans (hδe.trans hh)
    have hSdef : (∑ i, ‖f i‖ * rad i) = S := sum_congr rfl fun i _ => (hνrad i).symm
    have hSn : S^2 ≤ n := by
      have hCS := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt ‖f i‖)
        (fun i => Real.sqrt ‖f i‖ * rad i)
      have hpoint (i : I) : Real.sqrt ‖f i‖ * (Real.sqrt ‖f i‖ * rad i) = ‖f i‖ * rad i := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (norm_nonneg _)]
      simp only [hpoint, mul_pow, Real.sq_sqrt (norm_nonneg _), hrad₂, hSdef] at hCS
      exact hCS.trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg (α := ℝ) n))
    have hn3 : n = 3 := by
      by_contra! hn'
      have hn₂ : n ≤ 2 := by omega
      have hn₂' : (n : ℝ) ≤ 2 := by exact_mod_cast hn₂
      linarith only [hSn, hn₂', he₁, hnear]
    let τ : I → ℝ := fun i => ν i / S
    have hτ (i : I) : 0 ≤ τ i := div_nonneg (hν i) hS₀
    have hτ₁ : ∑ i, τ i = 1 := by
      simp only [τ, ← sum_div]
      exact div_self hSpos.ne'
    have hnormalize (F : I → I → ℝ) :
        (∑ i, ∑ j, τ i * τ j * F i j) = (∑ i, ∑ j, ν i * ν j * F i j) / S^2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [sum_div]
      exact sum_congr rfl fun j _ => by dsimp [τ]; ring
    have hnormed (F : I → I → ℝ) (hF : (∑ i, ∑ j, ν i * ν j * F i j) ≤ e) :
        (∑ i, ∑ j, τ i * τ j * F i j) ≤ e := by
      rw [hnormalize]
      apply (div_le_iff₀ (by positivity : 0 < S^2)).mpr
      exact hF.trans (le_mul_of_one_le_right he.le (one_le_pow₀ hS₁))
    have hP (z : Coordinates) (hz : dot z z = 1) :
        (∑ i, ‖f i‖ * rad i ^ 2 * (dot (u i) z)^2) = 1 := by
      have hh := hparseval hn3 z
      have hzz : (∑ k, (z k)^2) = 1 := by simpa [dot, pow_two] using hz
      change (∑ i, ‖f i‖ * rad i ^ 2 * (dot (u i) z)^2) = _ at hh
      exact hh.trans hzz
    have hharm : (∑ i, ∑ j, (‖f i‖ * rad i / S) * (‖f j‖ * rad j / S) *
        H4 3 (dot (u i) (u j))) ≤ e := by
      simpa only [τ, hνrad] using hnormed (fun i j => H4 3 (dot (u i) (u j))) hHcap
    have hquart : (∑ i, ∑ j, (‖f i‖ * rad i / S) * (‖f j‖ * rad j / S) *
        kllQ 3 |dot (u i) (u j)|) ≤ e := by
      simpa only [τ, hνrad] using hnormed (fun i j => kllQ 3 |dot (u i) (u j)|) hQcap
    obtain ⟨w, q, idx, sign, hw, hoff, hf, hq, hqcost, hsign, hfpositive, hY⟩ :=
      dim_three_frame_transfer_data hr hη hclusters
      u (fun i => ‖f i‖) rad S e (fun i => norm_nonneg _) hmass hrad hu
      hS₁ hSdef (by rw [hrad₂, hn3]; norm_num) (by simpa using h0) he.le hnear
      (min_le_left _ _) hP hharm hquart
    let c : ℝ := Real.sqrt 3
    have hc : 0 < c := by positivity
    have hSc : S ≤ c := (sq_le_sq₀ hS₀ hc.le).mp
      (by simpa only [c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_ofNat] using h0)
    let Y (j : Fin 6) := (sign j * rad (idx j) / c) • u (idx j)
    let g' (i j : V) := c • p (g i j)
    have hrev' (i j : V) (hij : G.Adj i j) : g' j i = -g' i j := by
      simp only [g', hrev i j hij, map_neg, smul_neg]
    have hcurl (j : Fin 6) (i k l : V) (hik : G.Adj i k) (hkl : G.Adj k l)
        (hil : G.Adj i l) : |dot (Y j) (g' i k + g' k l - g' i l)| ≤ 1 := by
      have hsign' : |sign j| = 1 := by rcases hsign j with h | h <;> simp [h]
      let F (v w : V) := ∑ k, rad (idx j) * u (idx j) k * p (g v w) k
      have hpair :
          dot (Y j) (g' i k + g' k l - g' i l) = sign j * (F i k + F k l - F i l) := by
        rw [show g' i k + g' k l - g' i l =
          c • (p (g i k) + p (g k l) - p (g i l)) by simp [g', smul_add, smul_sub]]
        rw [dot_smul_right₃, show Y j = (sign j * rad (idx j) / c) • u (idx j) by rfl,
          dot_smul_left₃]
        have hcanc : c * (sign j * rad (idx j) / c) = sign j * rad (idx j) := by
          field_simp
        rw [← mul_assoc, hcanc]
        unfold F dot
        simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib,
          sum_sub_distrib, mul_sum]
        ring_nf
      rw [hpair, abs_mul, hsign', one_mul]
      have hftri := (f (idx j)).le_opNorm (g i k + g k l - g i l)
      have hfreal : |f (idx j) (g i k + g k l - g i l)| ≤ ‖f (idx j)‖ :=
        by
          simpa only [Real.norm_eq_abs] using
            (hftri.trans (mul_le_of_le_one_right (norm_nonneg _) (htri' i k l hik hkl hil)))
      have hφ (v w : V) : f (idx j) (g v w) = ‖f (idx j)‖ * F v w := by
        rw [hp (idx j)]
        simp only [F, hνrad, mul_sum, mul_assoc]
      simp only [map_add, map_sub, hφ, ← mul_add, ← mul_sub, abs_mul,
        abs_of_nonneg (norm_nonneg (f (idx j)))] at hfreal
      by_contra! hlt
      have hh := mul_lt_mul_of_pos_left hlt (hfpositive j)
      exact (not_lt_of_ge hfreal) (by simpa only [mul_one] using hh)
    have hbal' (b : V → Coordinates) : (∑ i, τ i * dot (u i) (b (s i) - b (t i))) = 0 := by
      have hh (i : I) :
          τ i * dot (u i) (b (s i) - b (t i)) =
            (∑ k, ν i * u i k * (b (s i) k - b (t i) k)) / S := by
        rw [sum_div]
        unfold dot
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by dsimp [τ]; ring
      simp only [hh, ← sum_div, hprojected, zero_div]
    have htransfer := trace_le_of_frame_fit g' s t (fun i => i.property) u q τ hτ hτ₁.le
      hbal' w Y 2 r r 1 C (by norm_num) hr.le hr.le zero_lt_one hC hden
      (dim_three_frame_cover w hf) hq (by simpa only [τ, hνrad] using hqcost)
      hY hcurl (hfit hG w hw hoff hf) hrev'
    have hfact (i : I) : f i (x i) = (S/c) * (τ i * dot (u i) (g' (s i) (t i))) := by
      change f i (g (s i) (t i)) = _
      rw [hp i]
      have hrew : (∑ k, ν i * u i k * p (g (s i) (t i)) k) =
          ν i * dot (u i) (p (g (s i) (t i))) := by
        unfold dot
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [hrew, show g' (s i) (t i) = c • p (g (s i) (t i)) by rfl, dot_smul_right₃]
      have hc₀ : c ≠ 0 := hc.ne'
      have hS₀' : S ≠ 0 := hSpos.ne'
      dsimp [τ]
      field_simp
    have hle : (∑ i, f i (x i)) ≤ U := by
      rw [show (∑ i, f i (x i)) = (S/c) * (∑ i, τ i * dot (u i) (g' (s i) (t i))) by
        rw [mul_sum]; exact sum_congr rfl fun i _ => hfact i]
      have hpc : 0 ≤ S/c := div_nonneg hS₀ hc.le
      have hpc' : S/c ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using hSc)
      exact (mul_le_mul_of_nonneg_left (htransfer.trans hscale) hpc).trans
        (by simpa using mul_le_mul_of_nonneg_right hpc' hU)
    linarith only [hle, hbig, hδU]
  refine ⟨-a, fun v w hvw => ?_⟩
  let i : I := ⟨(v,w), hvw⟩
  have hi := (norm_le_pi_norm (x - D a) i).trans hgood
  change ‖g v w - (a v - a w)‖ ≤ K - (δ : ℝ) at hi
  convert hi using 2
  simp
  abel

#print axioms dim_three_gap_of_frame_fit

end KLLChordalGap
