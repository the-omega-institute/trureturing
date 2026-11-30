/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenGap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dimension-seven reconstruction follows from the spherical trace and exact frame fit. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStability

/-! # Transfer of the seven-dimensional frame bound -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- The exact equiangular-frame reconstruction estimate implies a uniform
dimension-seven gap for all real Banach norms. -/
theorem dim_seven_gap_of_frame_fit {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V] (hd : Module.finrank ℝ X = 7)
    {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1)
    (hfit : ∀ (v : Fin 28 → Fin 7 → ℝ),
      (∀ a, dot (v a) (v a) = 1) →
      (∀ a b, a ≠ b → |dot (v a) (v b)| = 1/3) →
      (∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0) →
      ∀ f : V → V → Fin 7 → ℝ,
      (∀ x y, G.Adj x y → f y x = -f x y) →
      (∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        |dot (v j) (f x y + f y z - f x z)| ≤ 1) →
      ∃ a : V → Fin 7 → ℝ, ∀ j x y, G.Adj x y →
        |dot (v j) (f x y + a x - a y)| ≤ (5/2 : ℝ) * (1 - 1/300)) :
    ∃ a : V → X, ∀ x y, G.Adj x y →
      ‖g x y + a x - a y‖ ≤ 5/2 - 1/(4800 : ℝ)^2 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let I := {p : V × V // G.Adj p.1 p.2}
  let : Fintype I := Fintype.ofFinite I
  let s (i : I) : V := i.val.1
  let t (i : I) : V := i.val.2
  let D : (V → X) →ₗ[ℝ] (I → X) :=
    { toFun := fun a i => a (s i) - a (t i)
      map_add' := by intros; ext i; simp; abel
      map_smul' := by intros; ext i; simp [smul_sub] }
  let f (i : I) := g (s i) (t i)
  obtain ⟨a, φ, hmass, hbal, hnorm⟩ := exists_best_approximation_dual D f
  have htri' (v w z : V) (hvw : G.Adj v w) (hwz : G.Adj w z) (hvz : G.Adj v z) :
      ‖g v w + g w z - g v z‖ ≤ 1 := by
    simpa [hrev v z hvz, sub_eq_add_neg] using htri v w z hvw hwz hvz
  obtain ⟨u, ν, R, hν, hu, hR, h0, h2, htrace, n, p, r, A, hnd, hr, hν',
      hr₂, hparseval, hres, hR', hpbal, hφ⟩ :=
    exists_spherical_trace_data (by decide : 2 ≤ 7) hd hG g hrev htri' s t
      (fun i => i.property) φ hmass hbal
  have htrace' : (∑ i, φ i (f i)) ≤ ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| := by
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
  have hfit' : (∑ i, φ i (f i)) ≤ 5/2 - 1/(4800 : ℝ)^2 := by
    have hK : kllBound 7 = (5/2 : ℝ) := by norm_num [kllBound]
    by_cases hnear : kllBound 7 - 1/(4800 : ℝ)^2 ≤
        ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|
    · have hunit (i : I) : dot (u i) (u i) = 1 := hu i
      obtain ⟨h0', -, -, -⟩ := seven_loss_budget u ν hν hunit h0 h2 hnear
      let μ (i : I) : ℝ := ‖φ i‖
      have hμ (i : I) : 0 ≤ μ i := norm_nonneg _
      let c (i : I) := Real.sqrt (μ i)
      have hcs := sum_mul_sq_le_sq_mul_sq univ c (fun i => c i * r i)
      have hwt (i : I) : c i * (c i * r i) = ν i := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hμ i), hν']
      have hsq (i : I) : (c i)^2 = μ i := Real.sq_sqrt (hμ i)
      simp only [hwt, mul_pow, hsq] at hcs
      change _ ≤ (∑ i, μ i) * ∑ i, μ i * (r i)^2 at hcs
      rw [show (∑ i, μ i * (r i)^2) = (n:ℝ) from hr₂] at hcs
      have hrad := hcs.trans ((mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg n)).trans_eq
        (one_mul _))
      have hn : n = 7 := by
        have hle : (699/100 : ℝ) ≤ n := h0'.trans hrad
        by_contra hne
        have hl : n ≤ 6 := by omega
        have hlo : (n : ℝ) ≤ 6 := by exact_mod_cast hl
        linarith
      have hp (z : Fin 7 → ℝ) :
          (∑ i, μ i * (r i)^2 * (dot (u i) z)^2) = dot z z := by
        simpa only [dot, pow_two] using hparseval hn z
      have hpb (b : V → Fin 7 → ℝ) :
          (∑ i, ν i * dot (u i) (b (s i) - b (t i))) = 0 := by
        simp only [dot, Pi.sub_apply, mul_sum]
        have he (i : I) :
            (∑ k, ν i * (u i k * (b (s i) k - b (t i) k))) =
              ∑ k, ν i * u i k * (b (s i) k - b (t i) k) :=
          sum_congr rfl fun _ _ => by ring
        simp only [he, hpbal b]
      let gc (x y : V) := p (g x y)
      have hgrev (x y : V) (hxy : G.Adj x y) : gc y x = -gc x y := by
        simp [gc, hrev x y hxy]
      have heval (i : I) (z : X) : φ i z = ν i * dot (u i) (p z) := by
        rw [hφ, dot, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      have hcurl (i : I) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z)
          (hxz : G.Adj x z) : μ i * |r i * dot (u i) (gc x y + gc y z - gc x z)| ≤ μ i := by
        let c₀ := g x y + g y z - g x z
        have heq : gc x y + gc y z - gc x z = p c₀ := by simp [gc, c₀, map_add, map_sub]
        rw [heq, ← abs_of_nonneg (hμ i), ← abs_mul, ← mul_assoc, ← hν', ← heval]
        rw [abs_of_nonneg (hμ i)]
        have hnorm : |φ i c₀| ≤ μ i * ‖c₀‖ := (φ i).le_opNorm _
        exact hnorm.trans ((mul_le_mul_of_nonneg_left (htri' x y z hxy hyz hxz) (hμ i)).trans_eq
          (mul_one _))
      have hr₂' : (∑ i, μ i * (r i)^2) = 7 := by simpa only [hn, Nat.cast_ofNat] using hr₂
      have hf := seven_trace_gap_of_frame_fit gc s t (fun i => i.property) hgrev u ν μ r
        hμ hmass hr hν' hr₂' hunit h0 h2 hnear hp hpb hcurl hfit
      simpa only [f, heval, gc] using hf
    · exact htrace'.trans ((lt_of_not_ge hnear).le.trans_eq (by rw [hK]))
  refine ⟨-a, fun v w hvw => ?_⟩
  let i : I := ⟨(v,w), hvw⟩
  have hi := (norm_le_pi_norm (f - D a) i).trans (hnorm ▸ hfit')
  change ‖g v w - (a v - a w)‖ ≤ _ at hi
  convert hi using 2
  simp
  abel

end KLLChordalGap
