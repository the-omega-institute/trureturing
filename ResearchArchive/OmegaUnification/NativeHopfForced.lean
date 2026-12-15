import NativeHopfEndpoint
namespace NativeHopfForced
open NativeWords NativeHopfScalar NativeHopfNormal NativeHopfCanonical NativeHopfEndpoint
open NativeHopfGap NativeHopfUnique NativeHopfTransfer NativeHopfGain Filter Real
open NativeHopfOriented NativeHopfRaw NativeHopfHex NativeHopfRigidity Quaternion
open scoped Topology
noncomputable section

theorem opposite (x : ℝ) : beam (output 4 x) = -beam (output 1 x) := by
  norm_num [beam,output,H,rot,spin,NativeHopfHex.sgn,axisI]
  ring

theorem bits : NativeHopfBit.bit 1 = true ∧ NativeHopfBit.bit 4 = true := by
  norm_num [NativeHopfBit.bit,NativeHopfBit.left,NativeHopfBit.right]

def exactOn (D : Bool → ℝ → ℝ) (r : ℝ) :=
  ∀ (g : Fin 64) (x : ℝ), |x| ≤ r →
    D (NativeHopfBit.bit g) (beam (output g x)) = x

theorem forced (D : Bool → ℝ → ℝ) (r : ℝ) (h : exactOn D r)
    (y : ℝ) (hy : |gap y| < 1/4) (hr : |readScalar true y| ≤ r) :
    D true y = readScalar true y := by
  let x := readScalar true y
  have sq : beam (output 1 x)^2 = y^2 := by
    have a := square 1 x
    rw [NativeHopfBit.law,bits.1] at a
    have e : π*x/64 = arcsin (y^2-1) := by
      simp only [x,readScalar,NativeHopfBit.sign,ite_true,one_mul]
      field_simp
    have u : y^2-1 ≤ 1 := by
      unfold gap at hy
      rw [← sq_abs]
      nlinarith [(abs_lt.mp hy).2,abs_nonneg y]
    rw [e,sin_arcsin (by nlinarith [sq_nonneg y]) u] at a
    simp only [NativeHopfBit.sign,ite_true,one_mul] at a
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · have t := h 1 x hr
    rwa [bits.1,e] at t
  · have t := h 4 x hr
    rwa [bits.2,opposite,e,neg_neg] at t

theorem universal (S : Finset ℕ) (k : ℕ → ℤ) (rh : RiemannHypothesis) :
    ∃ (C : ℝ) (y : ℕ → ℝ), 0 < C ∧
      (∀ n, |y n - sensor S (fun _ => 1) k n| = C*windowRate n) ∧
      ∀ (D : Bool → ℝ → ℝ) (r : ℝ), 0 < r → exactOn D r →
      ∀ᶠ n in atTop, 512/π*C*windowRate n <
        tail (tail (fun m => D true (y m))) n - remainder S n := by
  obtain ⟨C,y,hc,eq,w⟩ := endpoint S k rh
  refine ⟨C,y,hc,eq,?_⟩
  intro D r hr h
  have err : controlled (fun n => y n - sensor S (fun _ => 1) k n) :=
    ⟨C,hc.le,Eventually.of_forall fun n => (eq n).le⟩
  have a := vanishes _ ((noisy S (fun _ => 1) k y err).mpr rh)
  have b : Tendsto (fun n => readScalar true (y n)) atTop (𝓝 0) := by
    have t := ((a.add_const 1).pow 2).sub_const 1
    have u := Real.continuous_arcsin.continuousAt.tendsto.comp t
    simpa [Function.comp_def,readScalar,NativeHopfBit.sign,gap,sq_abs] using
      (u.const_mul 64).div_const π
  have same : ∀ᶠ n in atTop, D true (y n) = decoded (fun _ => 1) y n := by
    filter_upwards [a.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4)),
      b.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < r by simpa using hr))] with n i j
    rw [decoded,bits.1]
    exact forced D r h _ i j.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 same
  filter_upwards [eventually_ge_atTop N,w] with n hn hw
  have e : tail (tail (fun m => D true (y m))) n = tail (tail (decoded (fun _ => 1) y)) n := by
    unfold tail
    apply tsum_congr
    intro i
    apply tsum_congr
    intro j
    exact hN _ ((hn.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^i))).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  rwa [e]

#print axioms universal
#print axioms forced
end
end NativeHopfForced
