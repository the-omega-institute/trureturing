/- GID: D5/S3/Observer/Conditioning/TwoFrameAngleDesign
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoFrameAngleDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Only one doubled frame displacement reaches the optimal uniform antipodal threshold. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.TwoFrameAngleDesign
open Real

/-- The absolute change of either labelled port across a diameter with doubled endpoint angle q. -/
def gain (q : ℝ) : ℝ := 60*|sin q|/(257-32*cos q)

/-- The proposed physical angle between freely selected observation frames. -/
def angle : ℝ := arccos ((-32+sqrt (32^2+4*514*257))/1028)

/-- Larger of the two raw gains at the supplied doubled relative angle and angular state. -/
def reading (p : ℝ × ℝ) : ℝ := max (gain p.2) (gain (p.2+p.1))

private theorem calibration : π/4<angle ∧ angle<π/3 ∧
    514*(cos angle)^2+32*cos angle-257=0 := by
  let r := sqrt (32^2+4*514*257)
  let C := (-32+r)/1028
  have r2 : r^2=32^2+4*514*257 := sq_sqrt (by norm_num)
  have hr : 0≤r := sqrt_nonneg _
  have small : 1/2<C := by dsimp [C]; nlinarith only [r2,hr]
  have big : C<7/10 := by dsimp [C]; nlinarith only [r2,hr]
  have root : 514*C^2+32*C-257=0 := by dsimp [C]; linear_combination r2/2056
  have c : cos angle=C := cos_arccos (x:=C) (by linarith) (by linarith)
  refine ⟨?_,?_,by rwa [c]⟩
  · by_contra! h
    have order := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) h
    change cos (π/4)≤cos angle at order
    rw [cos_pi_div_four,c] at order
    nlinarith only [order,big,sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  · by_contra! h
    have order := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (arccos_le_pi _) h
    change cos angle≤cos (π/3) at order
    rw [cos_pi_div_three,c] at order
    linarith

private def a := π-3*angle
private def m := gain (π-angle)

private theorem widths : 0<a ∧ a<angle ∧ π=a+3*angle := by
  obtain ⟨h₁,h₂,_⟩ := calibration
  dsimp [a]
  exact ⟨by linarith,by linarith,by ring⟩

private theorem cos_compare {x y : ℝ} (hx : 0≤x) (hx' : x≤π) (hy : 0≤y) (hy' : y≤π) :
    cos x≤cos y ↔ y≤x := by
  refine ⟨fun h => le_of_not_gt fun h' => ?_,fun h => cos_le_cos_of_nonneg_of_le_pi hy hx' h⟩
  exact (not_lt_of_ge h) (cos_lt_cos_of_nonneg_of_le_pi hx hy' h')

private theorem floor_arc {q : ℝ} (q₀ : 0≤q) (qπ : q≤π) :
    m≤gain q ↔ a≤q ∧ q≤π-angle := by
  obtain ⟨blo,bhi,root⟩ := calibration
  obtain ⟨a₀,ab,_⟩ := widths
  let C := cos angle
  let X := cos q
  let K := (257+32*C)^2+32^2*(1-C^2)
  have cpos : 0<C := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have c₁ : C≤1 := cos_le_one _
  have x₁ : X≤1 := cos_le_one _
  have dc : 0<257+32*C := by linarith
  have dx : 0<257-32*X := by linarith
  have Kpos : 0<K := by dsimp [K]; nlinarith only [cpos]
  have sa := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤angle) (by linarith [pi_pos])
  have sq := sin_nonneg_of_nonneg_of_le_pi q₀ qπ
  have ca : cos a= -(4*C^3-3*C) := by rw [a,cos_pi_sub,cos_three_mul]
  have aπ : a≤π := by linarith [pi_pos]
  have ba : -C≤cos a := by
    have e := cos_le_cos_of_nonneg_of_le_pi a₀.le (by linarith [pi_pos]) (by linarith : a≤π-angle)
    simpa [C,cos_pi_sub] using e
  have factor :
      (sin q*(257+32*C))^2-(sin angle*(257-32*X))^2 =
        (X+C)*(cos a-X)*K := by
    rw [ca]
    dsimp [K,X,C]
    linear_combination (257+32*cos angle)^2*(sin_sq_add_cos_sq q) -
      (257-32*cos q)^2*(sin_sq_add_cos_sq angle) +
      2*(cos angle+cos q)*(64*(cos angle)^2+257*cos angle-32)*root
  change 60*|sin (π-angle)|/(257-32*cos (π-angle)) ≤ 60*|sin q|/(257-32*cos q) ↔ _
  rw [sin_pi_sub,cos_pi_sub,abs_of_nonneg sa,abs_of_nonneg sq]
  change 60*sin angle/(257-32*(-C)) ≤ 60*sin q/(257-32*X) ↔ _
  rw [show 257-32*(-C)=257+32*C by ring,div_le_div_iff₀ dc dx]
  have h1 := cos_compare q₀ qπ a₀.le aπ
  have h2 := cos_compare (by linarith [pi_pos] : 0≤π-angle) (by linarith [pi_pos]) q₀ qπ
  rw [cos_pi_sub] at h2
  change -C≤X ↔ q≤π-angle at h2
  change X≤cos a ↔ a≤q at h1
  rw [←h1,←h2]
  have up : 0≤sin q*(257+32*C) := mul_nonneg sq dc.le
  have low : 0≤sin angle*(257-32*X) := mul_nonneg sa dx.le
  have bridge := sq_le_sq₀ low up
  constructor
  · intro h
    have order : sin angle*(257-32*X)≤sin q*(257+32*C) := by linarith
    have product := sub_nonneg.mpr (bridge.mpr order)
    rw [factor] at product
    have p := nonneg_of_mul_nonneg_left product Kpos
    rcases mul_nonneg_iff.mp p with good|bad <;> constructor <;> linarith
  · rintro ⟨left,right⟩
    have p := mul_nonneg (mul_nonneg (by linarith : 0≤X+C) (by linarith : 0≤cos a-X)) Kpos.le
    rw [←factor] at p
    have ord := bridge.mp (sub_nonneg.mp p)
    linarith

private theorem gain_neg (q : ℝ) : gain (-q)=gain q := by simp [gain]

private theorem gain_mirror (q : ℝ) : gain (2*π-q)=gain q := by
  simp [gain,sin_sub,cos_sub]

private theorem low_band {q : ℝ} (lo : -π≤q) (hi : q≤2*π) (h : gain q<m) :
    q< -π+angle ∨ (-a<q ∧ q<a) ∨ (π-angle<q ∧ q<π+angle) ∨ 2*π-a<q := by
  by_cases neg : q<0
  · have h' : ¬m≤gain (-q) := by simpa only [gain_neg,not_le] using h
    rw [floor_arc (by linarith) (by linarith),not_and_or] at h'
    rcases h' with x|x
    · exact Or.inr (Or.inl ⟨by linarith,by linarith [widths.1]⟩)
    · exact Or.inl (by linarith)
  by_cases small : q≤π
  · have h' := not_le.mpr h
    rw [floor_arc (le_of_not_gt neg) small,not_and_or] at h'
    rcases h' with x|x
    · exact Or.inr (Or.inl ⟨by linarith [widths.1],by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith [calibration.1,pi_pos]⟩))
  · have h' : ¬m≤gain (2*π-q) := by simpa only [gain_mirror,not_le] using h
    rw [floor_arc (by linarith) (by linarith),not_and_or] at h'
    rcases h' with x|x
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith [calibration.1,pi_pos],by linarith⟩))

private theorem optimal (q : ℝ) (lo : -π≤q) (hi : q≤π) :
    m≤reading (2*angle,q) := by
  obtain ⟨a₀,ab,total⟩ := widths
  by_contra! h
  change max (gain q) (gain (q+2*angle))<m at h
  obtain ⟨one,two⟩ := max_lt_iff.mp h
  have first := low_band lo (by linarith [pi_pos]) one
  have second := low_band (by linarith : -π≤q+2*angle) (by linarith : q+2*angle≤2*π) two
  rcases first with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩|h <;>
    rcases second with g|⟨g₁,g₂⟩|⟨g₁,g₂⟩|g <;> linarith

private theorem suboptimal (d : ℝ) (lo : 0≤d) (hi : d≤π) (different : d≠2*angle) :
    ∃ q, -π≤q ∧ q≤π ∧ reading (d,q)<m := by
  obtain ⟨a₀,ab,total⟩ := widths
  rcases lt_or_gt_of_ne different with low|high
  · let q := π-d/2
    have q₀ : 0≤q := by dsimp [q]; linarith [pi_pos]
    have qπ : q≤π := by dsimp [q]; linarith
    have poor : gain q<m := by
      apply lt_of_not_ge
      intro h
      have := ((floor_arc q₀ qπ).mp h).2
      dsimp [q] at this; linarith
    refine ⟨q,by linarith [pi_pos],qπ,?_⟩
    change max (gain q) (gain (q+d))<m
    rw [show q+d=2*π-q by dsimp [q];ring,gain_mirror,max_self]
    exact poor
  · let q := a*(π-d)/(a+angle)
    have den : 0<a+angle := by linarith
    have q₀ : 0≤q := div_nonneg (mul_nonneg a₀.le (sub_nonneg.mpr hi)) den.le
    have qa : q<a := (div_lt_iff₀ den).mpr (mul_lt_mul_of_pos_left (by linarith) a₀)
    have rest : π-(q+d)=angle*(π-d)/(a+angle) := by
      dsimp [q]; field_simp; ring
    have r₀ : 0≤π-(q+d) := by rw [rest]; exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hi)) den.le
    have rb : π-(q+d)<angle := by
      rw [rest]
      exact (div_lt_iff₀ den).mpr (mul_lt_mul_of_pos_left (by linarith) (by linarith : 0<angle))
    refine ⟨q,by linarith [pi_pos],by linarith,?_⟩
    change max (gain q) (gain (q+d))<m
    apply max_lt_iff.mpr
    constructor
    · exact lt_of_not_ge fun h => (not_le.mpr qa) ((floor_arc q₀ (by linarith)).mp h).1
    · exact lt_of_not_ge fun h => (not_le.mpr (by linarith : π-angle<q+d))
        ((floor_arc (by linarith) (by linarith)).mp h).2

/-- The proposed uniform floor and its attained value for an arbitrary two-frame readout. -/
def designLaw (f : ℝ × ℝ → ℝ) (d : ℝ) : Prop :=
  ((∀ q : ℝ, -π≤q → q≤π → gain (π-angle)≤f (d,q)) ↔ d=2*angle) ∧
      (∀ p : ℝ × ℝ, p=(2*angle,π-angle) → f p=gain (π-angle))

/-- On the fundamental doubled displacement interval [0,π], the displayed uniform
antipodal threshold is feasible at a unique frame displacement and is attained there. -/
theorem unique_frame_threshold (d : ℝ) (lo : 0≤d) (hi : d≤π) :
    designLaw reading d := by
  constructor
  · constructor
    · intro h
      by_contra ne
      obtain ⟨q,l,r,fail⟩ := suboptimal d lo hi ne
      exact (not_lt_of_ge (h q l r)) fail
    · rintro rfl
      exact optimal
  · rintro p rfl
    change max (gain (π-angle)) (gain (π-angle+2*angle))=gain (π-angle)
    rw [show π-angle+2*angle=2*π-(π-angle) by ring,gain_mirror,max_self]

end D5.S3.Observer.Conditioning.TwoFrameAngleDesign
