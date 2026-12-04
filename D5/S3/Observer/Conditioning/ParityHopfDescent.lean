/- GID: D5/S3/Observer/Conditioning/ParityHopfDescent
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParityHopfDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The quarter-turn parity count separates two marks of each right-phase circle that all Hopf ray probes identify. -/
import D5.S3.Observer.Conditioning.ParityQuarterOrbit
import D5.S3.Geometry.UnitQuaternions.UnitQuaternionCircle
import D5.S3.Quantum.AURICOmega.QuaternionRayKernel

noncomputable section
open scoped Quaternion
namespace D5.S3.Observer.Conditioning.ParityHopfDescent
open Real ParityQuarterOrbit SimpleGraph.CirclePowerPath
open _root_.D5.S3.Quantum.AURICOmega.QuaternionRayKernel

abbrev Spin := unitary ℍ[ℝ]
structure Mark where
  spin : Spin
  turn : ℝ

/-- All unit-spinor ray probes applied to the preparation after the indicated right-phase shift. -/
def profile (m : Mark) : Spin → ℝ :=
  fun y => rayKernel y (m.spin * phase (2*π*m.turn))

/-- A full profile agrees along the fibre, while every decoder misses one of two specified marks. -/
def descentLaw (read : Mark → Spin → ℝ) (x : Spin) (r : ℝ) : Prop :=
  (∀ t : ℝ, read ⟨x,t⟩ = read ⟨x,0⟩) ∧
  views ⟨0,r⟩ = 4 ∧ views ⟨1/8,r⟩ = 0 ∧
  ∀ decoder : (Spin → ℝ) → ℕ,
    decoder (read ⟨x,0⟩) ≠ views ⟨0,r⟩ ∨ decoder (read ⟨x,1/8⟩) ≠ views ⟨1/8,r⟩

private theorem ray_profile (x : Spin) (t : ℝ) : profile ⟨x,t⟩=profile ⟨x,0⟩ := by
  funext y
  calc
    profile ⟨x,t⟩ y = rayKernel y x := rayKernel_mul_phase_right y x _ ⟨rfl,rfl⟩
    _ = profile ⟨x,0⟩ y := (rayKernel_mul_phase_right y x _ ⟨rfl,rfl⟩).symm

private theorem at_zero (r : ℝ) (rr : 0≤r) (small : r≤1/56) : views ⟨0,r⟩=4 := by
  have p := (quarter_orbit_count ⟨0,r⟩ le_rfl (by norm_num) rr small).2
  have s₀ : 0 ≤ sin (8*π*r) := sin_nonneg_of_mem_Icc
    ⟨by positivity,by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr small),pi_pos]⟩
  simpa [predicted,signal,coordinate,s₀] using p

private theorem at_eighth (r : ℝ) (rr : 0≤r) (small : r≤1/56) : views ⟨1/8,r⟩=0 := by
  have p := (quarter_orbit_count ⟨1/8,r⟩ (by norm_num) (by norm_num) rr small).2
  have value : signal ⟨1/8,r⟩=1 := by
    change |((Complex.exp ((2*π*(1/8) : ℝ)*Complex.I))^2).im|=1
    rw [pow_two,← Complex.exp_add,show (((2*π*(1/8) : ℝ):ℂ)*Complex.I +
      ((2*π*(1/8) : ℝ):ℂ)*Complex.I)=((π/2 : ℝ):ℂ)*Complex.I by push_cast; ring]
    simp
  have under (u : ℝ) (nonneg : 0≤u) (smaller : u<π/2) : sin u<1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl smaller
  have b₈ := under (8*π*r) (by positivity)
    (by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr small),pi_pos])
  have b₁₂ := under (12*π*r) (by positivity)
    (by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr small),pi_pos])
  rw [value] at p
  simpa only [predicted,ite_eq_right (not_le_of_gt b₈),ite_eq_right (not_le_of_gt b₁₂)] using p

/-- On every right-phase circle, all Hopf ray observations agree. At every small tolerance the
six-bit quarter-orbit count is four at the zero mark and zero at the eighth-turn mark, ruling
out any decoder of those ray observations even at a single fixed tolerance. -/
theorem hopf_parity_obstruction (x : Spin) (r : ℝ) (rr : 0≤r) (small : r≤1/56) :
    descentLaw profile x r := by
  refine ⟨ray_profile x,at_zero r rr small,at_eighth r rr small,?_⟩
  intro decoder
  rw [ray_profile x (1/8),at_zero r rr small,at_eighth r rr small]
  omega

end D5.S3.Observer.Conditioning.ParityHopfDescent
