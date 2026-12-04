/- GID: D5/S3/Observer/Conditioning/ParityHopfDescent
   generality: I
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

/-- A single decoder for all real marks on one right-phase fibre at radius r. -/
def decodable (read : Mark → Spin → ℝ) (x : Spin) (r : ℝ) : Prop :=
  ∃ decoder : (Spin → ℝ) → ℕ, ∀ t : ℝ, decoder (read ⟨x,t⟩) = views ⟨t,r⟩

/-- Full ray observations, the range of decodable counts, and the sharp eighth-turn witness. -/
def descentLaw (read : Mark → Spin → ℝ) (x : Spin) (r : ℝ) : Prop :=
  (∀ t : ℝ, read ⟨x,t⟩ = read ⟨x,0⟩) ∧
  (decodable read x r ↔ r < 0 ∨ 1/20 ≤ r) ∧
  (views ⟨0,r⟩ = 4 ∧ views ⟨1/8,r⟩ = 0 ↔ 0 ≤ r ∧ r < 1/24)

private theorem ray_profile (x : Spin) (t : ℝ) : profile ⟨x,t⟩=profile ⟨x,0⟩ := by
  funext y
  calc
    profile ⟨x,t⟩ y = rayKernel y x := rayKernel_mul_phase_right y x _ ⟨rfl,rfl⟩
    _ = profile ⟨x,0⟩ y := (rayKernel_mul_phase_right y x _ ⟨rfl,rfl⟩).symm

private theorem finite_count (t r : ℝ) (lo : 0≤t) (hi : t≤1/4) :
    let d := min t (1/4-t)
    views ⟨t,r⟩ = if d ≤ 2*r ∨ 1/4-d ≤ 3*r then 4 else if d ≤ 3*r then 2 else 0 := by
  obtain ⟨_,count,recover,_⟩ := quarter_orbit_count ⟨t,r⟩ lo hi
  rw [count]
  unfold predicted
  rw [recover]

private theorem uniform_views (t r : ℝ) (outside : r < 0 ∨ 1/20 ≤ r) :
    views ⟨t,r⟩ = if r<0 then 0 else 4 := by
  classical
  have phaseLaw (y : ℝ) : ParitySmallNoisePhaseDiagram.succeeds y r ↔ 0 ≤ r := by
    let u := Int.fract y
    have lo : 0 ≤ u := Int.fract_nonneg _
    have hi : u ≤ 1 := (Int.fract_lt_one _).le
    have circle (a : NonwrappingCubePhaseFits.Phase) (e : Fin 6 → NonwrappingCubePhaseFits.Phase) :
        ParitySmallNoisePhaseDiagram.score y r a e = ParitySmallNoisePhaseDiagram.score u r a e := by
      change (Finset.univ.filter fun w : NonwrappingCubePhaseFits.Word 6 =>
        ‖a+(∑ i∈w,e i)-(if decide (w.card%2=1) then (1:ℤ) else 0) • (y:NonwrappingCubePhaseFits.Phase)‖≤r).card =
        (Finset.univ.filter fun w : NonwrappingCubePhaseFits.Word 6 =>
        ‖a+(∑ i∈w,e i)-(if decide (w.card%2=1) then (1:ℤ) else 0) • (u:NonwrappingCubePhaseFits.Phase)‖≤r).card
      simp only [u,AddCircle.coe_fract]
    unfold ParitySmallNoisePhaseDiagram.succeeds
    simp_rw [circle]
    change ParitySmallNoisePhaseDiagram.succeeds u r ↔ _
    have m := (ParitySmallNoisePhaseDiagram.parity_phase_diagram r).1 u
    change (u∈Set.Icc (0:ℝ) 1 ∧ ParitySmallNoisePhaseDiagram.succeeds u r) ↔ _ at m
    simp only [show u∈Set.Icc (0:ℝ) 1 from ⟨lo,hi⟩,true_and] at m
    rw [m]
    unfold ParitySmallNoisePhaseDiagram.bands
    rcases outside with h|h <;> grind
  unfold views
  simp_rw [phaseLaw]
  split_ifs <;> simp_all [not_lt]

/-- A fibre admits a decoder exactly when the quarter counts are constant. The
specified zero and eighth marks have counts four and zero exactly up to the open radius 1/24. -/
theorem hopf_parity_obstruction (x : Spin) (r : ℝ) : descentLaw profile x r := by
  refine ⟨ray_profile x,⟨?_,?_⟩,?_⟩
  · rintro ⟨decoder,reads⟩
    by_contra! inner
    obtain ⟨nonneg,under⟩ := inner
    have same := (reads 0).symm.trans ((congrArg decoder (ray_profile x (1/10))).symm.trans (reads (1/10)))
    have at0 := finite_count 0 r le_rfl (by norm_num)
    have at10 := finite_count (1/10) r (by norm_num) (by norm_num)
    norm_num at at0 at10
    split_ifs at at0 at10 <;> grind
  · intro h
    exact ⟨fun _ => if r<0 then 0 else 4,fun t => (uniform_views t r h).symm⟩
  · rw [finite_count 0 r le_rfl (by norm_num),finite_count (1/8) r (by norm_num) (by norm_num)]
    norm_num
    split_ifs <;> grind

end D5.S3.Observer.Conditioning.ParityHopfDescent
