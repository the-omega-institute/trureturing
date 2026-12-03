/- GID: D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/SingleCalibrationShell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single fourth-phase readout identifies rational shell phases with an everywhere discontinuous inverse. -/
import D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.IsLUB

open Filter Topology
namespace D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
open CayleySharedLegGap

/-- Real and imaginary numerators of the fourth power of a planar spin. -/
def fourthX {K : Type*} [CommRing K] (a b : K) := a^4-6*a^2*b^2+b^4
def fourthY {K : Type*} [CommRing K] (a b : K) := 4*a*b*(a^2-b^2)

/-- The two components of the normalized fourth phase on the shell of squared radius N. -/
def horizontal (N a b : ℚ) : ℚ := fourthX a b / N^2
def measured (N a b : ℚ) : ℚ := fourthY a b / N^2

private theorem fourth_norm (a b : ℚ) :
    (fourthX a b)^2+(fourthY a b)^2=(a^2+b^2)^4 := by unfold fourthX fourthY; ring

private theorem no_half_square (p : ℚ) (h : 2*p^2=1) : False := by
  have hr : 2*(p:ℝ)^2=1 := by exact_mod_cast h
  have hsq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have habs : (|(2*p:ℝ)|)^2 = 2 := by rw [sq_abs]; nlinarith
  have hr' : √(2:ℝ) = |(2*p:ℝ)| := by
    nlinarith [abs_nonneg (2*(p:ℝ)), Real.sqrt_nonneg (2:ℝ)]
  apply irrational_sqrt_two
  refine ⟨|2*p|, ?_⟩
  push_cast
  exact hr'.symm

private theorem exclude_mirror {N a b c d : ℚ} (hN : 0 < N)
    (hab : a^2+b^2=N) (hcd : c^2+d^2=N)
    (hy : fourthY a b = fourthY c d) (hx : fourthX c d = -fourthX a b) : False := by
  let p := a*c-b*d
  let q := a*d+b*c
  have hpq : p^2+q^2=N^2 := by
    calc p^2+q^2 = (a^2+b^2)*(c^2+d^2) := by dsimp [p,q]; ring
         _ = N^2 := by rw [hab,hcd]; ring
  have hprod : fourthX p q = fourthX a b * fourthX c d - fourthY a b * fourthY c d := by
    dsimp [p,q,fourthX,fourthY]; ring
  rw [hx, ← hy] at hprod
  have hn := fourth_norm a b
  rw [hab] at hn
  have hfour : fourthX p q = -N^4 := by nlinarith only [hprod,hn]
  have hid : 2*(p^2-q^2)^2 = fourthX p q + (p^2+q^2)^2 := by unfold fourthX; ring
  rw [hpq,hfour] at hid
  have heq : p^2=q^2 := by nlinarith only [hid,sq_nonneg (p^2-q^2)]
  apply no_half_square (p/N)
  field_simp [ne_of_gt hN]
  nlinarith only [hpq,heq]

/-- A single exact reading on a fixed positive rational norm shell determines the horizontal component. -/
private theorem shell_identification (N a b c d : ℚ) (hN : 0 < N)
    (hab : a^2+b^2=N) (hcd : c^2+d^2=N) (h : measured N a b = measured N c d) :
    horizontal N a b = horizontal N c d := by
  have hs : fourthY a b = fourthY c d := by
    simpa [measured, div_left_inj' (pow_ne_zero 2 (ne_of_gt hN))] using h
  have h₁ := fourth_norm a b
  have h₂ := fourth_norm c d
  rw [hab,hs] at h₁
  rw [hcd] at h₂
  have he : (fourthX c d)^2 = (fourthX a b)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with same | mirror
  · simp [horizontal,same]
  · exact (exclude_mirror hN hab hcd hs mirror).elim


private theorem rotation_limit :
    ∃ t : ℕ → ℚ, Tendsto (fun k => (cayleyCos (t k):ℝ)) atTop (𝓝 (√2/2)) ∧
      Tendsto (fun k => (cayleySin (t k):ℝ)) atTop (𝓝 (√2/2)) := by
  let z : ℝ := √2-1
  obtain ⟨t, _, _, ht⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
    (Rat.cast_strictMono (K := ℝ)).monotone z
  have ht' : Tendsto (fun k => (t k:ℝ)) atTop (𝓝 z) := ht
  have hd : 1+z^2≠0 := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have hx : (1-z^2)/(1+z^2)=√2/2 := by
    field_simp; dsimp [z]; linear_combination (-√2)*hsq
  have hy : 2*z/(1+z^2)=√2/2 := by
    field_simp; dsimp [z]; linear_combination (2-√2)*hsq
  refine ⟨t, ?_, ?_⟩
  · rw [← hx]
    simpa [cayleyCos, Pi.div_def] using (tendsto_const_nhds.sub (ht'.pow 2)).div
      (tendsto_const_nhds.add (ht'.pow 2)) hd
  · rw [← hy]
    simpa [cayleySin, Pi.div_def] using (tendsto_const_nhds.mul ht').div
      (tendsto_const_nhds.add (ht'.pow 2)) hd

/-- Every shell point admits a shell-preserving sequence with the same limiting reading and opposite nonzero horizontal limit. -/
theorem mirror_sequence (N a b : ℚ) (hN : 0 < N) (hab : a^2+b^2=N) :
    horizontal N a b ≠ 0 ∧ ∃ A B : ℕ → ℚ,
      (∀ k, (A k)^2 + (B k)^2=N) ∧
      Tendsto (fun k => (measured N (A k) (B k):ℝ)) atTop (𝓝 (measured N a b:ℝ)) ∧
      Tendsto (fun k => (horizontal N (A k) (B k):ℝ)) atTop (𝓝 (-(horizontal N a b:ℝ))) := by
  have hx0 : fourthX a b ≠ 0 := by
    intro hz
    exact exclude_mirror hN hab hab rfl (by rw [hz,neg_zero])
  refine ⟨div_ne_zero hx0 (pow_ne_zero _ (ne_of_gt hN)), ?_⟩
  obtain ⟨t, htC, htS⟩ := rotation_limit
  let A := fun k => a*cayleyCos (t k)+b*cayleySin (t k)
  let B := fun k => a*cayleySin (t k)-b*cayleyCos (t k)
  have hA : Tendsto (fun k => (A k:ℝ)) atTop (𝓝 ((a:ℝ)*(√2/2)+(b:ℝ)*(√2/2))) := by
    simpa [A] using (tendsto_const_nhds.mul htC).add (tendsto_const_nhds.mul htS)
  have hB : Tendsto (fun k => (B k:ℝ)) atTop (𝓝 ((a:ℝ)*(√2/2)-(b:ℝ)*(√2/2))) := by
    simpa [B] using (tendsto_const_nhds.mul htS).sub (tendsto_const_nhds.mul htC)
  have hr : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hfour : (√(2:ℝ))^4=4 := by nlinarith [congrArg (fun x:ℝ => x^2) hr]
  have hPolyY : fourthY ((a:ℝ)*(√2/2)+(b:ℝ)*(√2/2)) ((a:ℝ)*(√2/2)-(b:ℝ)*(√2/2))
      = fourthY (a:ℝ) b := by
    unfold fourthY; linear_combination ((a:ℝ)^3*b-a*b^3)*hfour
  have hPolyX : fourthX ((a:ℝ)*(√2/2)+(b:ℝ)*(√2/2)) ((a:ℝ)*(√2/2)-(b:ℝ)*(√2/2))
      = -fourthX (a:ℝ) b := by
    unfold fourthX; linear_combination (-(a:ℝ)^4/4+3*a^2*b^2/2-(b:ℝ)^4/4)*hfour
  refine ⟨A,B,?_,?_,?_⟩
  · intro k
    have hn : 1+(t k)^2≠0 := by positivity
    rw [← hab]
    dsimp [A,B,cayleyCos,cayleySin]
    field_simp
    ring
  · have hlim : Tendsto (fun k => fourthY (A k:ℝ) (B k:ℝ)/(N:ℝ)^2) atTop
        (𝓝 (fourthY ((a:ℝ)*(√2/2)+(b:ℝ)*(√2/2)) ((a:ℝ)*(√2/2)-(b:ℝ)*(√2/2))/(N:ℝ)^2)) :=
      (((tendsto_const_nhds.mul hA).mul hB).mul ((hA.pow 2).sub (hB.pow 2))).div_const _
    rw [hPolyY] at hlim
    simpa [measured, fourthY] using hlim
  · have hlim : Tendsto (fun k => fourthX (A k:ℝ) (B k:ℝ)/(N:ℝ)^2) atTop
        (𝓝 (fourthX ((a:ℝ)*(√2/2)+(b:ℝ)*(√2/2)) ((a:ℝ)*(√2/2)-(b:ℝ)*(√2/2))/(N:ℝ)^2)) :=
      (((hA.pow 4).sub ((tendsto_const_nhds.mul (hA.pow 2)).mul (hB.pow 2))).add (hB.pow 4)).div_const _
    rw [hPolyX, neg_div] at hlim
    simpa [horizontal, fourthX] using hlim

/-- The measured values obtained at the prescribed squared radius. -/
def shellReadings (N : ℚ) : Set ℝ :=
  {r | ∃ a b : ℚ, a^2+b^2=N ∧ (measured N a b : ℝ)=r}

/-- A decoder on the measured set recovers the missing fourth-phase component exactly. -/
def Decodes (N : ℚ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℚ, x^2+y^2=N → f (measured N x y) = (horizontal N x y : ℝ)

/-- Exact decoding is possible. Every exact decoder is discontinuous at every attainable reading,
even relative to the readings from this same shell. -/
theorem inverse_discontinuous (N : ℚ) (hN : 0<N) :
    (∃ f : ℝ → ℝ, Decodes N f) ∧ ∀ (f : ℝ → ℝ), Decodes N f →
      ∀ a b : ℚ, a^2+b^2=N → ¬ ContinuousWithinAt f (shellReadings N) (measured N a b) := by
  classical
  constructor
  · let f : ℝ → ℝ := fun r => if h : r ∈ shellReadings N then
      (horizontal N h.choose h.choose_spec.choose:ℝ) else 0
    refine ⟨f, ?_⟩
    intro a b hab
    have hm : (measured N a b:ℝ) ∈ shellReadings N := ⟨a,b,hab,rfl⟩
    simp only [f,dite_eq_left hm]
    have pair := hm.choose_spec.choose_spec
    have heq : measured N hm.choose hm.choose_spec.choose = measured N a b :=
      Rat.cast_injective (α := ℝ) pair.2
    exact_mod_cast shell_identification N _ _ _ _ hN pair.1 hab heq
  · intro f hf a b hab hc
    obtain ⟨hne,A,B,hAB,hs,hx⟩ := mirror_sequence N a b hN hab
    have hw : Tendsto (fun k => (measured N (A k) (B k):ℝ)) atTop
        (𝓝[shellReadings N] (measured N a b:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall (fun k => ⟨A k,B k,hAB k,rfl⟩)⟩
    have htrue : Tendsto (fun k => (horizontal N (A k) (B k):ℝ)) atTop (𝓝 (horizontal N a b:ℝ)) := by
      rw [← hf a b hab]
      exact (hc.tendsto.comp hw).congr (fun k => hf _ _ (hAB k))
    have hr := tendsto_nhds_unique htrue hx
    have hz : (horizontal N a b:ℝ) = 0 := by linarith
    exact hne (by exact_mod_cast hz)

end D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
