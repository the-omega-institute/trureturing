/- GID: D5/S3/Observer/Conditioning/ParityQuarterOrbit
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParityQuarterOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The absolute imaginary part of the squared unit phase counts successful quarter-turn views for the noisy six-bit parity table. -/
import D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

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

/-- Recover the folded phase from its squared-mode coordinate and count both antipodal pairs. -/
def predicted (p : Trial) (a : ℝ) : ℕ :=
  let d := arcsin a / (4*π)
  if d ≤ 2*p.radius ∨ 1/4-d ≤ 3*p.radius then 4
  else if d ≤ 3*p.radius then 2 else 0

/-- Squared-mode signal on the phase of the given trial. -/
def signal (p : Trial) := coordinate p.phase

/-- Agreement of the indexed views on the entire observed fiber of one trial. -/
def fixedLabels (read : Trial → ℝ) (p : Trial) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → read ⟨t,p.radius⟩ = read p →
    ∀ k : Fin 4, succeeds (p.phase+k.val/4) p.radius ↔ succeeds (t+k.val/4) p.radius

/-- A single decoder on the signal and index works everywhere at this radius. -/
def decodesLabels (read : Trial → ℝ) (r : ℝ) : Prop :=
  ∃ decode : ℝ → Fin 4 → Prop, ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 →
    ∀ k : Fin 4, decode (read ⟨t,r⟩) k ↔ succeeds (t+k.val/4) r

/-- The signal recovers the folded phase and count and classifies when indexed views can be recovered. -/
def orbitLaw (read : Trial → ℝ) (p : Trial) : Prop :=
  read {p with phase := p.phase+1/4} = read p ∧ views p = predicted p (read p) ∧
  arcsin (read p)/(4*π) = min p.phase (1/4-p.phase) ∧
  (fixedLabels read p ↔ views p ≠ 2) ∧ (decodesLabels read p.radius ↔ p.radius≤0 ∨ 1/20≤p.radius)

private theorem in_phase (y r : ℝ) (lo : 0≤y) (hi : y≤1) :
    succeeds y r ↔ bands r y := by
  have h := (parity_phase_diagram r).1 y
  change ((y∈Icc (0:ℝ) 1 ∧ succeeds y r) ↔ y∈Icc (0:ℝ) 1 ∧ bands r y) at h
  simpa only [show y∈Icc (0:ℝ) 1 from ⟨lo,hi⟩,true_and] using h

private theorem coordinate_eq (x : ℝ) : coordinate x=|sin (4*π*x)| := by
  unfold coordinate
  congr 1
  rw [pow_two,← Complex.exp_add]
  rw [show (((2*π*x : ℝ):ℂ)*Complex.I + ((2*π*x : ℝ):ℂ)*Complex.I) =
    ((4*π*x : ℝ):ℂ)*Complex.I by push_cast; ring]
  simp [Complex.exp_im]


private theorem folded (x : ℝ) (lo : 0≤x) (hi : x≤1/4) :
    coordinate x=sin (4*π*min x (1/4-x)) := by
  rw [coordinate_eq,abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨by positivity,by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hi)]⟩)]
  rcases le_total x (1/4-x) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,show 4*π*(1/4-x)=π-(4*π*x) by ring,sin_pi_sub]

private def evenPair (t r : ℝ) : Prop := t ≤ 3*r ∨ 1/4-t ≤ 2*r

local instance (t r : ℝ) : Decidable (evenPair t r) := Classical.propDecidable _

private theorem indexed_pair (t r : ℝ) (lo : 0≤t) (hi : t≤1/4) (k : Fin 4) :
    succeeds (t+k.val/4) r ↔
      (if k=0 ∨ k=2 then evenPair t r else evenPair (1/4-t) r) := by
  rw [in_phase] <;> fin_cases k <;> norm_num [bands,evenPair] <;> grind

private theorem pair_total (t r : ℝ) (lo : 0≤t) (hi : t≤1/4) :
    views ⟨t,r⟩ = (if evenPair t r then 2 else 0) +
      (if evenPair (1/4-t) r then 2 else 0) := by
  classical
  change (Finset.univ.filter (fun k : Fin 4 => succeeds (t+k.val/4) r)).card = _
  simp_rw [indexed_pair t r lo hi]
  simp only [Fin.card_filter_univ_succ']
  by_cases h : evenPair t r <;> by_cases j : evenPair (1/4-t) r <;> norm_num [h,j]

private theorem phase_count (p : Trial) (lo : 0≤p.phase) (hi : p.phase≤1/4)
    :
    views p = (if min p.phase (1/4-p.phase) ≤ 2*p.radius ∨ 1/4 - min p.phase (1/4-p.phase) ≤ 3*p.radius then 4
    else if min p.phase (1/4-p.phase) ≤ 3*p.radius then 2 else 0) := by
  rcases p with ⟨t,r⟩
  rw [pair_total t r lo hi]
  dsimp only
  unfold evenPair
  rcases le_total t (1/4-t) with hx|hx
  · rw [min_eq_left hx]
    split_ifs <;> grind
  · rw [min_eq_right hx]
    split_ifs <;> grind

private theorem count_readout (p : Trial) (lo : 0≤p.phase) (hi : p.phase≤1/4) :
    signal {p with phase := p.phase+1/4} = signal p ∧ views p = predicted p (signal p) ∧
    arcsin (signal p)/(4*π) = min p.phase (1/4-p.phase) := by
  constructor
  · change coordinate (p.phase+1/4)=coordinate p.phase
    rw [coordinate_eq,coordinate_eq,show 4*π*(p.phase+1/4)=4*π*p.phase+π by ring,
      sin_add_pi,abs_neg]
  let d := min p.phase (1/4-p.phase)
  have d₀ : 0≤d := le_min lo (by linarith)
  have d₁ : d≤1/8 := by dsimp [d]; rcases le_total p.phase (1/4-p.phase) with h|h <;> grind
  have left : -(π/2) ≤ 4*π*d := le_trans (by linarith [pi_pos]) (mul_nonneg (by positivity) d₀)
  have right : 4*π*d ≤ π/2 := by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr d₁)]
  have recover : arcsin (signal p)/(4*π) = d := by
    change arcsin (coordinate p.phase)/(4*π) = d
    rw [folded p.phase lo hi,arcsin_sin left right]
    field_simp
  refine ⟨?_,recover⟩
  rw [phase_count p lo hi]
  unfold predicted
  rw [recover]

private theorem uniform (t r : ℝ) (lo : 0≤t) (hi : t≤1/4)
    (h : views ⟨t,r⟩ ≠ 2) (k : Fin 4) :
    succeeds (t+k.val/4) r ↔ views ⟨t,r⟩ = 4 := by
  rw [indexed_pair t r lo hi, pair_total t r lo hi]
  rw [pair_total t r lo hi] at h
  split_ifs at * <;> grind

private theorem reflected_signal (t : ℝ) (lo : 0≤t) (hi : t≤1/4) :
    coordinate (1/4-t) = coordinate t := by
  rw [folded t lo hi,folded (1/4-t) (by linarith) (by linarith)]
  rw [show 1/4-(1/4-t)=t by ring,min_comm]

private theorem reflected_disagrees (t r : ℝ) (lo : 0≤t) (hi : t≤1/4)
    (two : views ⟨t,r⟩ = 2) : ¬fixedLabels signal ⟨t,r⟩ := by
  intro fixed
  have a := fixed (1/4-t) (by linarith) (by linarith) (reflected_signal t lo hi) 0
  change succeeds (t+(0 : Fin 4).val/4) r ↔ succeeds (1/4-t+(0 : Fin 4).val/4) r at a
  rw [indexed_pair t r lo hi, indexed_pair (1/4-t) r (by linarith) (by linarith)] at a
  rw [pair_total t r lo hi] at two
  simp only [true_or,ite_true] at a
  split_ifs at two <;> grind

private theorem fiber_criterion (t r : ℝ) (lo : 0≤t) (hi : t≤1/4) :
    fixedLabels signal ⟨t,r⟩ ↔ views ⟨t,r⟩ ≠ 2 := by
  refine ⟨fun fixed two => reflected_disagrees t r lo hi two fixed,?_⟩
  intro different u ulo uhi same k
  have left := (count_readout ⟨t,r⟩ lo hi).2.1
  have right := (count_readout ⟨u,r⟩ ulo uhi).2.1
  have counts : views ⟨u,r⟩ = views ⟨t,r⟩ := by
    rw [right,left,same]; rfl
  rw [uniform t r lo hi different,uniform u r ulo uhi (counts ▸ different),counts]

private theorem decoding_range (r : ℝ) :
    decodesLabels signal r ↔ r≤0 ∨ 1/20≤r := by
  constructor
  · rintro ⟨decode,all⟩
    by_contra! interior
    let d := min (5*r/2) (1/8-r/2)
    have hpos : 2*r < d := lt_min (by linarith [interior.1]) (by linarith [interior.2])
    have hthree : d ≤ 3*r := (min_le_left _ _).trans (by linarith [interior.1])
    have short : d < 1/8 := lt_of_le_of_lt (min_le_right _ _) (by linarith [interior.1])
    have far : 3*r < 1/4-d := by
      have h : d ≤ 1/8-r/2 := min_le_right _ _
      linarith [interior.2]
    have lo : 0≤d := by linarith [interior.1]
    have hi : d≤1/4 := by linarith
    have two : views ⟨d,r⟩ = 2 := by
      rw [pair_total d r lo hi]
      have a : evenPair d r := Or.inl hthree
      have b : ¬evenPair (1/4-d) r := by unfold evenPair; push Not; constructor <;> linarith
      rw [ite_eq_left a,ite_eq_right b]
    apply reflected_disagrees d r lo hi two
    intro t tlo thi eqv k
    exact ((all d lo hi k).symm.trans (eqv ▸ all t tlo thi k))
  · intro exterior
    refine ⟨fun a _ => predicted ⟨0,r⟩ a = 4,?_⟩
    intro t lo hi k
    have calcCount := (count_readout ⟨t,r⟩ lo hi).2.1
    change views ⟨t,r⟩ = predicted ⟨0,r⟩ (signal ⟨t,r⟩) at calcCount
    change predicted ⟨0,r⟩ (signal ⟨t,r⟩) = 4 ↔ _
    rw [←calcCount]
    apply Iff.symm
    apply uniform t r lo hi
    rw [pair_total t r lo hi]
    have same : evenPair t r ↔ evenPair (1/4-t) r := by
      unfold evenPair
      rcases exterior with h|h <;> constructor <;> intro h' <;> rcases h' with h'|h' <;> first | (left; linarith) | (right; linarith) | (by_contra! hh; linarith)
    by_cases h : evenPair t r
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]; decide
    · rw [ite_eq_right h,ite_eq_right (fun x => h (same.mpr x))]; decide

/-- The squared-mode signal gives the count. Its fiber fixes every indexed view exactly
when the count is zero or four. All fibers admit a common decoder precisely outside
the open radius interval (0,1/20). -/
theorem quarter_orbit_count (p : Trial) (lo : 0≤p.phase) (hi : p.phase≤1/4)
    : orbitLaw signal p := by
  obtain ⟨rot,count,recover⟩ := count_readout p lo hi
  exact ⟨rot,count,recover,fiber_criterion p.phase p.radius lo hi,decoding_range p.radius⟩

end D5.S3.Observer.Conditioning.ParityQuarterOrbit
