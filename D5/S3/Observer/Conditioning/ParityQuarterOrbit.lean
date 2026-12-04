/- GID: D5/S3/Observer/Conditioning/ParityQuarterOrbit
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParityQuarterOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The absolute imaginary part of the squared unit phase counts successful quarter-turn views for the noisy six-bit parity table. -/
import D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace D5.S3.Observer.Conditioning.ParityQuarterOrbit
open Real Set ParitySmallNoisePhaseDiagram

/-- Four views of one phase configuration, indexed in quarter turns. -/
structure Trial where
  phase : ℝ
  radius : ℝ

/-- Number of the four rotated contrasts for which an affine circle trial reaches 36 parity matches. -/
def views (p : Trial) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).filter fun i =>
    succeeds (p.phase+i.val/4) p.radius).card

/-- Absolute imaginary coordinate after squaring the unit phase. -/
def coordinate (x : ℝ) := |((Complex.exp ((2*Real.pi*x : ℝ)*Complex.I))^2).im|

/-- In the inner band all views succeed, and the surrounding shell retains a single antipodal pair. -/
def predicted (p : Trial) (a : ℝ) : ℕ :=
  if a ≤ sin (8*π*p.radius) then 4
  else if a ≤ sin (12*π*p.radius) then 2 else 0

/-- Squared-mode signal on the phase of the given trial. -/
def signal (p : Trial) := coordinate p.phase

/-- The same signal must survive a quarter turn and recover the actual orbit count. -/
def orbitLaw (read : Trial → ℝ) (p : Trial) : Prop :=
  read {p with phase := p.phase+1/4} = read p ∧ views p = predicted p (read p)

private theorem in_phase (y r : ℝ) (lo : 0≤y) (hi : y≤1) (rr : 0≤r) (small : r≤1/56) :
    succeeds y r ↔ bands r y := by
  have h := (parity_phase_diagram r rr small).1 y
  change ((y∈Icc (0:ℝ) 1 ∧ succeeds y r) ↔ y∈Icc (0:ℝ) 1 ∧ bands r y) at h
  simpa only [show y∈Icc (0:ℝ) 1 from ⟨lo,hi⟩,true_and] using h

private theorem coordinate_eq (x : ℝ) : coordinate x=|sin (4*π*x)| := by
  unfold coordinate
  congr 1
  rw [pow_two,← Complex.exp_add]
  rw [show (((2*π*x : ℝ):ℂ)*Complex.I + ((2*π*x : ℝ):ℂ)*Complex.I) =
    ((4*π*x : ℝ):ℂ)*Complex.I by push_cast; ring]
  simp [Complex.exp_im]


private theorem sine_cap (d u : ℝ) (d₀ : 0≤d) (d₁ : d≤1/8)
    (u₀ : 0≤u) (u₁ : u≤1/8) :
    sin (4*π*d) ≤ sin (4*π*u) ↔ d≤u := by
  have angles (a : ℝ) (ha : 0≤a) (hb : a≤1/8) : 4*π*a∈Icc (-(π/2)) (π/2) :=
    ⟨by nlinarith only [mul_nonneg pi_pos.le ha,pi_pos],
      by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hb)]⟩
  rw [strictMonoOn_sin.le_iff_le (angles d d₀ d₁) (angles u u₀ u₁)]
  exact mul_le_mul_iff_right₀ (by positivity : 0<4*π)

private theorem folded (x : ℝ) (lo : 0≤x) (hi : x≤1/4) :
    coordinate x=sin (4*π*min x (1/4-x)) := by
  rw [coordinate_eq,abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨by positivity,by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hi)]⟩)]
  rcases le_total x (1/4-x) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,show 4*π*(1/4-x)=π-(4*π*x) by ring,sin_pi_sub]

private theorem phase_count (p : Trial) (lo : 0≤p.phase) (hi : p.phase≤1/4)
    (rr : 0≤p.radius) (small : p.radius≤1/56) :
    views p = (if min p.phase (1/4-p.phase) ≤ 2*p.radius then 4
    else if min p.phase (1/4-p.phase) ≤ 3*p.radius then 2 else 0) := by
  classical
  let x := p.phase
  let r := p.radius
  have bandsAt (k : Fin 4) : succeeds (x+k.val/4) r ↔ bands r (x+k.val/4) := by
    apply in_phase _ _ _ _ rr small <;> fin_cases k <;> dsimp [x] <;> linarith
  change (Finset.univ.filter fun k : Fin 4 => succeeds (x+k.val/4) r).card = _
  simp_rw [bandsAt]
  simp only [Fin.card_filter_univ_succ']
  norm_num [Fin.val_succ,bands,x,r]
  split_ifs <;> grind

/-- A representative in a quarter turn determines all four rotated parity decisions through
the absolute imaginary coordinate of its squared unit phase. -/
theorem quarter_orbit_count (p : Trial) (lo : 0≤p.phase) (hi : p.phase≤1/4)
    (rr : 0≤p.radius) (small : p.radius≤1/56) : orbitLaw signal p := by
  constructor
  · change coordinate (p.phase+1/4)=coordinate p.phase
    rw [coordinate_eq,coordinate_eq,show 4*π*(p.phase+1/4)=4*π*p.phase+π by ring,
      sin_add_pi,abs_neg]
  change views p = predicted p (coordinate p.phase)
  let d := min p.phase (1/4-p.phase)
  have d₀ : 0≤d := le_min lo (by linarith)
  have d₁ : d≤1/8 := by dsimp [d]; rcases le_total p.phase (1/4-p.phase) with h|h <;> grind
  rw [phase_count p lo hi rr small]
  unfold predicted
  rw [folded p.phase lo hi,show 8*π*p.radius = 4*π*(2*p.radius) by ring,
    show 12*π*p.radius = 4*π*(3*p.radius) by ring]
  simp only [← show d=min p.phase (1/4-p.phase) from rfl,
    sine_cap d (2*p.radius) d₀ d₁ (by linarith) (by linarith),
    sine_cap d (3*p.radius) d₀ d₁ (by linarith) (by linarith)]

end D5.S3.Observer.Conditioning.ParityQuarterOrbit
