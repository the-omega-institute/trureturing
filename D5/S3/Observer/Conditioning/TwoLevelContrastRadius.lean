/- GID: D5/S3/Observer/Conditioning/TwoLevelContrastRadius
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoLevelContrastRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Half-contrast transport gives an exact endpoint criterion for the least circle fit radius. -/
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
namespace D5.S3.Observer.Conditioning.TwoLevelContrastRadius

abbrev Phase := AddCircle (1 : ℝ)

/-- A fixed prediction shape and a free common origin on the retained menu. -/
structure Trial (n : ℕ) where
  role : Fin n → Bool
  shape : Fin n → Phase
  menu : Finset (Fin n)
  origin : Phase
  contrast : ℝ

private def target (b : Bool) (d : ℝ) : Phase := if b then (d : Phase) else 0

/-- Largest angular residual among retained addresses, with zero for an empty menu. -/
def error {n} (t : Trial n) : ℝ :=
  ((t.menu.sup fun i => nndist (t.origin+t.shape i) (target (t.role i) t.contrast)) : NNReal)

/-- Translate the common origin by half the chosen change of real lift. -/
def shift {n} (t : Trial n) (d : ℝ) : Trial n :=
  {t with origin:=t.origin+(((d-t.contrast)/2:ℝ):Phase),contrast:=d}

/-- A protocol specifies permitted pairs of prediction shape and retained menu. -/
structure Protocol (n : ℕ) where
  role : Fin n → Bool
  allows : (Fin n → Phase) → Finset (Fin n) → Prop

/-- Allowed shapes and masks are evaluated before varying the common origin. -/
def admits {n} (p : Protocol n) (t : Trial n) : Prop :=
  t.role=p.role ∧ p.allows t.shape t.menu

/-- Radii achieved by bounding every retained residual in an allowed trial. -/
def feasible {n} (p : Protocol n) (d : ℝ) : Set ℝ :=
  {e | ∃ t : Trial n, admits p t ∧ t.contrast=d ∧ error t ≤ e}

private theorem real_shift (x : ℝ) : ‖(x : Phase)‖ ≤ |x| := by
  exact QuotientAddGroup.norm_mk_le_norm

private theorem single (a : Phase) (b : Bool) (d d' : ℝ) :
    dist (a+(((d'-d)/2:ℝ):Phase)) (target b d') ≤ dist a (target b d) + |d'-d|/2 := by
  let step := (d'-d)/2
  have moved := dist_triangle (a+(step:Phase)) (target b d+(step:Phase)) (target b d')
  rw [dist_add_right] at moved
  apply moved.trans
  apply add_le_add_right
  cases b with
  | false =>
    simpa [target,step,abs_div] using real_shift ((d'-d)/2)
  | true =>
    simp only [target,ite_true,dist_eq_norm]
    rw [←AddCircle.coe_add,←AddCircle.coe_sub]
    have diff : d+step-d' = -((d'-d)/2) := by
      dsimp [step]
      ring
    rw [diff]
    simpa [abs_div] using real_shift (-((d'-d)/2))

private theorem transport {n : ℕ} (t : Trial n) (d : ℝ) :
    error (shift t d) ≤ error t + |d-t.contrast|/2 := by
  let delta : NNReal := ⟨|d-t.contrast|/2,by positivity⟩
  have h : (t.menu.sup fun i => nndist ((shift t d).origin+(shift t d).shape i)
        (target ((shift t d).role i) d)) ≤
      (t.menu.sup fun i => nndist (t.origin+t.shape i) (target (t.role i) t.contrast)) + delta := by
    apply Finset.sup_le
    intro i hi
    have prev := Finset.le_sup (s:=t.menu)
      (f:=fun j => nndist (t.origin+t.shape j) (target (t.role j) t.contrast)) hi
    apply le_trans _ (add_le_add_left prev delta)
    change dist ((t.origin+(((d-t.contrast)/2:ℝ):Phase))+t.shape i) (target (t.role i) d)
      ≤ dist (t.origin+t.shape i) (target (t.role i) t.contrast) + |d-t.contrast|/2
    simpa only [add_right_comm t.origin] using single (t.origin+t.shape i) (t.role i) t.contrast d
  exact_mod_cast h

/-- Moving the origin by half the contrast change controls the fit error. Zero-radius
feasibility at contrast zero and the quarter-turn obstruction at half contrast are
necessary and sufficient for the attained radius s/2 throughout the shorter arc. -/
theorem two_level_fit_radius_endpoints {n : ℕ} (t : Trial n) (d : ℝ) :
    error (shift t d) ≤ error t + |d-t.contrast|/2 ∧
    ∀ p : Protocol n,
      ((0 : ℝ) ∈ feasible p 0 ∧ ∀ e ∈ feasible p (1/2), (1/4 : ℝ) ≤ e) ↔
      (∀ s : ℝ, 0 ≤ s → s ≤ 1/2 → IsLeast (feasible p s) (s/2)) := by
  refine ⟨transport t d, ?_⟩
  intro p
  constructor
  · rintro ⟨hzero, antipodal⟩ s lo hi
    obtain ⟨zero, permitted, atZero, eZero⟩ := hzero
    refine ⟨⟨shift zero s, permitted, rfl, ?_⟩, ?_⟩
    · have move := transport zero s
      rw [atZero, sub_zero, abs_of_nonneg lo] at move
      linarith
    · rintro e ⟨f, accepted, contrast, bound⟩
      have legal : admits p (shift f (1/2)) := accepted
      have half := antipodal (error (shift f (1/2))) ⟨shift f (1/2),legal,rfl,le_rfl⟩
      have extend := transport f (1/2)
      rw [contrast, abs_of_nonneg (by linarith : 0 ≤ (1/2 : ℝ)-s)] at extend
      linarith
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [zero_div] using (h 0 le_rfl (by norm_num)).1
    · intro e he
      calc
        (1/4 : ℝ) = (1/2 : ℝ)/2 := by norm_num
        _ ≤ e := (h (1/2) (by norm_num) le_rfl).2 he

/-- An allowed zero shape supplies zero-radius feasibility. Together with the antipodal
obstruction, it yields the attained radius d/2 throughout the shorter arc. -/
theorem two_level_fit_radius {n : ℕ} (t : Trial n) (d : ℝ) :
    error (shift t d) ≤ error t + |d-t.contrast|/2 ∧
    ∀ p : Protocol n, (∃ menu, p.allows (fun _ => 0) menu) →
      (∀ e ∈ feasible p (1/2), (1/4:ℝ) ≤ e) →
      0 ≤ d → d ≤ 1/2 → IsLeast (feasible p d) (d/2) := by
  obtain ⟨move, endpoints⟩ := two_level_fit_radius_endpoints t d
  refine ⟨move, ?_⟩
  intro p const antipodal lo hi
  obtain ⟨menu,permit⟩ := const
  let zero : Trial n := ⟨p.role,fun _ => 0,menu,0,0⟩
  have zeroErr : error zero=0 := by simp [error,zero,target]
  have hzero : (0 : ℝ) ∈ feasible p 0 := ⟨zero,⟨rfl,permit⟩,rfl,zeroErr.le⟩
  exact (endpoints p).mp ⟨hzero,antipodal⟩ d lo hi

end D5.S3.Observer.Conditioning.TwoLevelContrastRadius
