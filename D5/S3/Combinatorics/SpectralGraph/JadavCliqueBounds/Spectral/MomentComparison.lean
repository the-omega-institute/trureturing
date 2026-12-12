/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/MomentComparison
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/MomentComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Strict clique-bound comparisons from four trace moments and clique growth. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.ComparisonEstimates
import Mathlib.Analysis.SpecificLimits.Basic

/-! Strict clique-bound comparisons from four trace moments and clique growth. -/

open Filter
open scoped Topology
namespace Jadav42427
noncomputable section

def LabeledGraph := Σ n : ℕ, SimpleGraph (Fin (n+1))

def size (z : LabeledGraph) : ℝ := ((z.1+1 : ℕ) : ℝ)

def cliqueboundComparison {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : Prop :=
  let N := ((n+1 : ℕ) : ℝ)
  0 < N - adjEigs G 0 ∧ 0 < N - Real.sqrt (adjacencyEnergy G) ∧
    0 < N - Real.sqrt (laplacianEnergy G) ∧
    N / (N - adjEigs G 0) < N / (N - Real.sqrt (adjacencyEnergy G)) ∧
    N / (N - Real.sqrt (adjacencyEnergy G)) < N / (N - Real.sqrt (laplacianEnergy G)) ∧
    N / (N - Real.sqrt (laplacianEnergy G)) < G.cliqueNum

def adjLimit (k : ℕ) : ℝ := if k = 2 then 1 else if k = 4 then 2 else 0
def lapLimit (k : ℕ) : ℝ := if k = 2 then 2 else if k = 4 then 9 else 0

theorem tendsto_of_error {α : Type*} {F : Filter α} {x b e : α → ℝ} {v : ℝ}
    (hb : Tendsto b F (𝓝 v)) (he : Tendsto e F (𝓝 0))
    (h : ∀ z, |x z - b z| ≤ e z) : Tendsto x F (𝓝 v) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hb.sub he)
    (by simpa only [add_zero] using hb.add he)
  · exact fun z => by linarith [(abs_le.mp (h z)).1]
  · exact fun z => by linarith [(abs_le.mp (h z)).2]

theorem eventually_spectral_comparison
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (F : Filter LabeledGraph)
    (hN : Tendsto size F atTop)
    (hT : ∀ k ∈ ({1,2,3,4} : Finset ℕ),
      Tendsto (fun z : LabeledGraph => tAdj z.2 p k) F (𝓝 (adjLimit k)))
    (hU : ∀ k ∈ ({1,2,3,4} : Finset ℕ),
      Tendsto (fun z : LabeledGraph => tLap z.2 p k) F (𝓝 (lapLimit k)))
    (c : ℝ) (hc : p^2+2*p*(1-p) < c) :
    ∀ᶠ z in F, adjEigs z.2 0 < Real.sqrt (adjacencyEnergy z.2) ∧
      adjacencyEnergy z.2 < laplacianEnergy z.2 ∧ laplacianEnergy z.2 ≤ c * size z ^ 2 := by
  let v := p*(1-p)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp')
  let σ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  let S (z : LabeledGraph) := scale p (z.1+1)
  let T (k : ℕ) (z : LabeledGraph) := tAdj z.2 p k
  let U (k : ℕ) (z : LabeledGraph) := tLap z.2 p k
  let a (z : LabeledGraph) := -p / S z
  let b (z : LabeledGraph) := U 1 z - p / S z
  have t1 : Tendsto (T 1) F (𝓝 0) := by simpa [T, adjLimit] using hT 1 (by decide)
  have t2 : Tendsto (T 2) F (𝓝 1) := by simpa [T, adjLimit] using hT 2 (by decide)
  have t3 : Tendsto (T 3) F (𝓝 0) := by simpa [T, adjLimit] using hT 3 (by decide)
  have t4 : Tendsto (T 4) F (𝓝 2) := by simpa [T, adjLimit] using hT 4 (by decide)
  have u1 : Tendsto (U 1) F (𝓝 0) := by simpa [U, lapLimit] using hU 1 (by decide)
  have u2 : Tendsto (U 2) F (𝓝 2) := by simpa [U, lapLimit] using hU 2 (by decide)
  have u3 : Tendsto (U 3) F (𝓝 0) := by simpa [U, lapLimit] using hU 3 (by decide)
  have u4 : Tendsto (U 4) F (𝓝 9) := by simpa [U, lapLimit] using hU 4 (by decide)
  have hi : Tendsto (fun z => (size z)⁻¹) F (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hRootInv : Tendsto (fun z => (Real.sqrt (size z))⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hSInv : Tendsto (fun z => (S z)⁻¹) F (𝓝 0) := by
    simpa only [S, scale, mul_inv, mul_zero, σ, v, size] using hRootInv.const_mul σ⁻¹
  have ha : Tendsto a F (𝓝 0) := by
    simpa only [a, div_eq_mul_inv, mul_zero] using hSInv.const_mul (-p)
  have hb : Tendsto b F (𝓝 0) := by
    simpa only [b, div_eq_mul_inv, mul_zero, sub_zero] using u1.sub (hSInv.const_mul p)
  let Q (z : LabeledGraph) := adjEigs z.2 0 / size z
  let D (z : LabeledGraph) := avgDegree z.2 / size z
  have ht4N : Tendsto (fun z => T 4 z / size z) F (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using t4.mul hi
  have hu4N : Tendsto (fun z => U 4 z / size z) F (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using u4.mul hi
  have hQ : Tendsto Q F (𝓝 p) := by
    apply tendsto_of_error
      (b := fun z => (1 - (size z)⁻¹) * p)
      (e := fun z => σ * Real.sqrt (Real.sqrt (T 4 z / size z)))
    · simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub hi).mul_const p
    · simpa only [Real.sqrt_zero, mul_zero] using ht4N.sqrt.sqrt.const_mul σ
    · exact fun z => normalized_top_bound z.2 p hp hp'
  have hD : Tendsto D F (𝓝 p) := by
    have hkey (z : LabeledGraph) : D z = p + σ * (Real.sqrt (size z))⁻¹ * b z := by
      have hn : 0 < size z := by unfold size; positivity
      have hs := scale_pos hp hp' (Nat.succ_ne_zero z.1)
      have hrew : b z = (avgDegree z.2 - size z * p) / S z :=
        (lap_shift_eq z.2 p (Nat.succ_ne_zero z.1) hs.ne').symm
      rw [hrew]
      have hS : S z = σ * Real.sqrt (size z) := rfl
      conv_rhs => rw [hS]
      have hr := Real.sq_sqrt hn.le
      unfold D
      field_simp [hn.ne', hσ.ne', (Real.sqrt_pos.mpr hn).ne']
      rw [hr]
      ring
    change Tendsto (fun z => D z) F (𝓝 p)
    simp_rw [hkey]
    simpa only [mul_zero, add_zero] using ( (hRootInv.const_mul σ).mul hb).const_add p
  let eA (z : LabeledGraph) := energyError (size z) (a z) (T 2 z) (T 4 z)
  let eL (z : LabeledGraph) := energyError (size z) (b z) (U 2 z) (U 4 z)
  have eAt : Tendsto eA F (𝓝 0) := by
    simpa [eA, energyError] using
      (((ha.abs.const_mul (2:ℝ)).mul t2.sqrt).add ((ha.pow 2).const_mul (3:ℝ))).add
        (ht4N.sqrt.const_mul (2:ℝ))
  have eLt : Tendsto eL F (𝓝 0) := by
    simpa [eL, energyError] using
      (((hb.abs.const_mul (2:ℝ)).mul u2.sqrt).add ((hb.pow 2).const_mul (3:ℝ))).add
        (hu4N.sqrt.const_mul (2:ℝ))
  let r (x y : ℝ) := 1/10 + x/8 + y/40
  let uA (z : LabeledGraph) := (T 2 z + (3/5)*T 1 z + (3/10)*T 3 z + r (T 2 z) (T 4 z))/2
  let lA (z : LabeledGraph) := (T 2 z + (3/5)*T 1 z + (3/10)*T 3 z - r (T 2 z) (T 4 z))/2
  let lL (z : LabeledGraph) := (U 2 z - (3/5)*U 1 z - (3/10)*U 3 z - r (U 2 z) (U 4 z))/2
  have rtA : Tendsto (fun z => r (T 2 z) (T 4 z)) F (𝓝 (11/40)) := by
    convert ((t2.div_const (8:ℝ)).const_add (1/10)).add (t4.div_const (40:ℝ)) using 1
    norm_num
  have rtL : Tendsto (fun z => r (U 2 z) (U 4 z)) F (𝓝 (23/40)) := by
    convert ((u2.div_const (8:ℝ)).const_add (1/10)).add (u4.div_const (40:ℝ)) using 1
    norm_num
  have uAt : Tendsto uA F (𝓝 (51/80)) := by
    convert ((((t2.add (t1.const_mul (3/5))).add (t3.const_mul (3/10))).add rtA).div_const 2)
      using 1
    norm_num
  have lAt : Tendsto lA F (𝓝 (29/80)) := by
    convert ((((t2.add (t1.const_mul (3/5))).add (t3.const_mul (3/10))).sub rtA).div_const 2)
      using 1
    norm_num
  have lLt : Tendsto lL F (𝓝 (57/80)) := by
    convert ((((u2.sub (u1.const_mul (3/5))).sub (u3.const_mul (3/10))).sub rtL).div_const 2)
      using 1
    norm_num
  have hQsq : Tendsto (fun z => posSq (Q z)) F (𝓝 (p^2)) := by
    simpa only [posSq, max_eq_left hp.le] using (hQ.max (tendsto_const_nhds (x := (0:ℝ)))).pow 2
  let Aupper (z : LabeledGraph) := posSq (Q z) + v*(uA z + eA z)
  let Llower (z : LabeledGraph) := D z ^ 2 + v*(lL z - eL z)
  let Lupper (z : LabeledGraph) := D z ^ 2 + v*(U 2 z + eL z)
  have hAU : Tendsto Aupper F (𝓝 (p^2 + v*(51/80))) := by
    simpa only [Aupper, add_zero] using hQsq.add ((uAt.add eAt).const_mul v)
  have hLL : Tendsto Llower F (𝓝 (p^2 + v*(57/80))) := by
    simpa only [Llower, sub_zero] using (hD.pow 2).add ((lLt.sub eLt).const_mul v)
  have hLU : Tendsto Lupper F (𝓝 (p^2 + v*2)) := by
    simpa only [Lupper, add_zero] using (hD.pow 2).add ((u2.add eLt).const_mul v)
  have hTail : ∀ᶠ z in F, 0 < lA z - eA z :=
    (by simpa only [sub_zero] using lAt.sub eAt :
      Tendsto (fun z => lA z-eA z) F (𝓝 (29/80))).eventually_const_lt
      (by norm_num)
  have hSep := hAU.eventually_lt hLL (by linarith : p^2+v*(51/80) < p^2+v*(57/80))
  have hCap := hLU.eventually_lt_const (by dsimp [v]; nlinarith only [hc] : p^2+v*2 < c)
  filter_upwards [hTail, hSep, hCap] with z za zsep zcap
  have hN' : 0 < size z := by unfold size; positivity
  have hN2 := sq_pos_of_pos hN'
  have hs := scale_pos hp hp' (Nat.succ_ne_zero z.1)
  have hEA := abs_le.mp (adj_energy_error z.2 p hp hp')
  have hEL := abs_le.mp (lap_energy_error z.2 p hp hp')
  have hCA := abs_le.mp (certificate_normalized _ (centeredAdj_hermitian z.2 p) hs.le
    (Nat.succ_ne_zero z.1)).1
  have hCL := abs_le.mp (certificate_normalized _ (centeredLap_hermitian z.2 p) hs.le
    (Nat.succ_ne_zero z.1)).2
  have hL2 := spectralNegative_le_second _ (centeredLap_hermitian z.2 p) hs.le
  let AP := spectralPositive (centeredAdj z.2 p) (centeredAdj_hermitian z.2 p) (S z)
  let LN := spectralNegative (centeredLap z.2 p) (centeredLap_hermitian z.2 p) (S z)
  have hAl : lA z ≤ AP := by
    have h := hCA.1
    change -(r (T 2 z) (T 4 z)) ≤ 2*AP-(T 2 z+(3/5)*T 1 z+(3/10)*T 3 z) at h
    dsimp only [lA]
    linarith
  have hAu : AP ≤ uA z := by
    have h := hCA.2
    change 2*AP-(T 2 z+(3/5)*T 1 z+(3/10)*T 3 z) ≤ r (T 2 z) (T 4 z) at h
    dsimp only [uA]
    linarith
  have hLl : lL z ≤ LN := by
    have h := hCL.1
    change -r (U 2 z) (U 4 z) ≤ 2*LN-(U 2 z-(3/5)*U 1 z-(3/10)*U 3 z) at h
    dsimp only [lL]
    linarith
  have hLu : LN ≤ U 2 z := hL2
  have Aformula : posSq (Q z) = posSq (adjEigs z.2 0) / size z ^ 2 := by
    unfold Q
    rw [div_eq_inv_mul, posSq_mul_nonneg _ _ (inv_nonneg.mpr hN'.le), inv_pow, div_eq_inv_mul]
  have Dformula : D z ^ 2 = avgDegree z.2 ^ 2 / size z ^ 2 := div_pow _ _ _
  have hAlo : 0 < (adjacencyEnergy z.2 - posSq (adjEigs z.2 0)) / size z ^ 2 := by
    have hi := hEA.1
    change -(v*eA z) ≤ (adjacencyEnergy z.2 - posSq (adjEigs z.2 0)) / size z^2 - v*AP at hi
    nlinarith only [hi, mul_pos hv za, mul_le_mul_of_nonneg_left hAl hv.le]
  have hAup : adjacencyEnergy z.2 / size z ^ 2 ≤ Aupper z := by
    have hi := hEA.2
    change (adjacencyEnergy z.2 - posSq (adjEigs z.2 0)) / size z^2 - v*AP ≤ v*eA z at hi
    rw [sub_div] at hi
    unfold Aupper
    rw [Aformula]
    nlinarith only [hi, mul_le_mul_of_nonneg_left hAu hv.le]
  have hLlo : Llower z ≤ laplacianEnergy z.2 / size z ^ 2 := by
    have hi := hEL.1
    change -(v*eL z) ≤ (laplacianEnergy z.2 - avgDegree z.2^2) / size z^2 - v*LN at hi
    rw [sub_div] at hi
    unfold Llower
    rw [Dformula]
    nlinarith only [hi, mul_le_mul_of_nonneg_left hLl hv.le]
  have hLup : laplacianEnergy z.2 / size z ^ 2 ≤ Lupper z := by
    have hi := hEL.2
    change (laplacianEnergy z.2 - avgDegree z.2^2) / size z^2 - v*LN ≤ v*eL z at hi
    rw [sub_div] at hi
    unfold Lupper
    rw [Dformula]
    nlinarith only [hi, mul_le_mul_of_nonneg_left hLu hv.le]
  have hTop : posSq (adjEigs z.2 0) < adjacencyEnergy z.2 :=
    sub_pos.mp ((div_pos_iff_of_pos_right hN2).mp hAlo)
  exact ⟨(le_max_left _ _).trans_lt (by
     have h := Real.sqrt_lt_sqrt (posSq_nonneg _) hTop
     rwa [posSq, Real.sqrt_sq (le_max_right _ _)] at h),
    (div_lt_div_iff_of_pos_right hN2).mp (hAup.trans_lt (zsep.trans_le hLlo)),
    (div_le_iff₀ hN2).mp ((hLup.trans_lt zcap).le)⟩

end
end Jadav42427
