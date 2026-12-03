/- GID: D5/S3/Observer/Conditioning/TwoLevelContrastRadius
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoLevelContrastRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Wrapped half-displacement is the sharp transport modulus, and two endpoint conditions determine the attained radius at every contrast. -/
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

private theorem circle_step (a : Phase) (b : Bool) (c d : ℝ) :
    dist (a + (((d-c)/2 : ℝ) : Phase)) (target b d) ≤
      dist a (target b c) + ‖(((d-c)/2 : ℝ) : Phase)‖ := by
  let x : ℝ := (d-c)/2
  have h := dist_triangle (a + (x : Phase)) (target b c + (x : Phase)) (target b d)
  rw [dist_add_right] at h
  apply h.trans
  apply add_le_add_right
  cases b with
  | false => simp [target, dist_eq_norm, x]
  | true =>
    simp only [target, ite_true, dist_eq_norm]
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
    have hx : c + x - d = -x := by dsimp [x]; ring
    rw [hx, AddCircle.coe_neg, norm_neg]

private theorem transport {n : ℕ} (t : Trial n) (d : ℝ) :
    error (shift t d) ≤ error t + ‖(((d-t.contrast)/2 : ℝ) : Phase)‖ := by
  let x : NNReal := ⟨‖(((d-t.contrast)/2 : ℝ) : Phase)‖, norm_nonneg _⟩
  have h : (t.menu.sup fun i => nndist ((shift t d).origin + (shift t d).shape i)
      (target ((shift t d).role i) d)) ≤
      (t.menu.sup fun i => nndist (t.origin + t.shape i) (target (t.role i) t.contrast)) + x := by
    apply Finset.sup_le
    intro i hi
    have prev := Finset.le_sup (s := t.menu)
      (f := fun j => nndist (t.origin + t.shape j) (target (t.role j) t.contrast)) hi
    apply le_trans _ (add_le_add_left prev x)
    change dist ((t.origin + (((d-t.contrast)/2 : ℝ) : Phase)) + t.shape i) (target (t.role i) d)
      ≤ dist (t.origin + t.shape i) (target (t.role i) t.contrast) + ‖(((d-t.contrast)/2 : ℝ) : Phase)‖
    simpa only [add_right_comm t.origin] using circle_step (t.origin + t.shape i) (t.role i) t.contrast d
  exact_mod_cast h

private def sharp (c : ℝ) : Trial 1 := ⟨fun _ => false, fun _ => 0, {0}, 0, c⟩

private theorem singleton_attains (c d : ℝ) :
    error (shift (sharp c) d) - error (sharp c) = ‖(((d-c)/2 : ℝ) : Phase)‖ := by
  simp [error, shift, sharp, target]

private theorem real_transport {n : ℕ} (t : Trial n) (d : ℝ) :
    error (shift t d) ≤ error t + |d-t.contrast|/2 := by
  apply (transport t d).trans
  apply add_le_add_right
  have realBound (x : ℝ) : ‖(x:Phase)‖ ≤ |x| := QuotientAddGroup.norm_mk_le_norm
  simpa [abs_div] using realBound ((d-t.contrast)/2)

private theorem two_sided {n : ℕ} (t : Trial n) (d : ℝ) :
    |error (shift t d)-error t| ≤ ‖(((d-t.contrast)/2 : ℝ) : Phase)‖ := by
  have forward := transport t d
  have reverse := transport (shift t d) t.contrast
  have unwind : shift (shift t d) t.contrast = t := by
    cases t
    simp only [shift,Trial.mk.injEq,true_and,and_true]
    rw [add_assoc,←AddCircle.coe_add]
    simp [show ∀ c : ℝ, (d-c)/2+(c-d)/2=0 by intro c; ring]
  rw [unwind] at reverse
  change error t ≤ error (shift t d) + ‖(((t.contrast-d)/2:ℝ):Phase)‖ at reverse
  rw [show (t.contrast-d)/2 = -((d-t.contrast)/2) by ring,AddCircle.coe_neg,norm_neg] at reverse
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem retag {n : ℕ} (p : Protocol n) {a b : ℝ} (hab : (a:Phase)=(b:Phase)) :
    feasible p a = feasible p b := by
  have put {c d : ℝ} (h : (c:Phase)=(d:Phase)) :
      feasible p c ⊆ feasible p d := by
    rintro e ⟨t,ht,atC,he⟩
    refine ⟨{t with contrast:=d},ht,rfl,?_⟩
    have eq (z : Bool) : target z d = target z t.contrast := by
      rw [atC]
      cases z <;> simp [target,h]
    simpa only [error,eq] using he
  exact Set.Subset.antisymm (put hab) (put hab.symm)

private theorem interval_radius {n : ℕ} (p : Protocol n) (hzero : (0:ℝ)∈feasible p 0)
    (r h : ℝ) (budget : |r|+|h-r|=1/2)
    (obstruct : ∀ e ∈ feasible p h, (1/4:ℝ)≤e) :
    IsLeast (feasible p r) (|r|/2) := by
  obtain ⟨z,hz,cz,ez⟩ := hzero
  refine ⟨⟨shift z r,hz,rfl,?_⟩,?_⟩
  · have moved := real_transport z r
    rw [cz,sub_zero] at moved
    linarith
  · rintro e ⟨t,ht,ct,et⟩
    have moved := real_transport t h
    rw [ct] at moved
    have back := obstruct (error (shift t h)) ⟨shift t h,ht,rfl,le_rfl⟩
    linarith

private theorem full_circle {n : ℕ} (p : Protocol n) :
    ((0:ℝ)∈feasible p 0 ∧ ∀ e ∈ feasible p (1/2), (1/4:ℝ)≤e) ↔
    (∀ s : ℝ, IsLeast (feasible p s) (‖(s:Phase)‖/2)) := by
  constructor
  · rintro ⟨hz,ha⟩ s
    let u := AddCircle.equivIco 1 (-(1/2:ℝ)) (s:Phase)
    let r : ℝ := u.val
    have hrep : (r:Phase) = (s:Phase) := AddCircle.coe_equivIco
    have hlow : -(1/2:ℝ) ≤ r := u.property.1
    have hh : r < -(1/2:ℝ)+1 := u.property.2
    have hr : r ≤ 1/2 := by linarith
    have habs : ‖(r:Phase)‖ = |r| := by
      apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      simpa using abs_le.mpr ⟨hlow,hr⟩
    rw [←retag p hrep,←hrep,habs]
    by_cases h : 0≤r
    · apply interval_radius p hz r (1/2) _ ha
      rw [abs_of_nonneg h,abs_of_nonneg (by linarith : 0≤1/2-r)]
      ring
    · have same : (((-(1/2):ℝ)):Phase) = (((1/2:ℝ)):Phase) := by
        rw [show (-(1/2):ℝ)=(1/2)-1 by ring,AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
      apply interval_radius p hz r (-(1/2))
      · rw [abs_of_nonpos (by linarith : r≤0),abs_of_nonpos (by linarith : -(1/2)-r≤0)]
        ring
      · rwa [retag p same]
  · intro every
    refine ⟨?_,?_⟩
    · simpa using (every 0).1
    · intro e he
      have cap := (every (1/2)).2 he
      rwa [show ‖(((1/2:ℝ)):Phase)‖ = 1/2 by simpa using AddCircle.norm_half_period_eq (1:ℝ),
        show (1/2:ℝ)/2=1/4 by norm_num] at cap

/-- The first estimate uses the measured trial's original error. The singleton
certifies attainment for each real lift change. The protocol conclusion runs around the entire circle. -/
def radiusLaw {n : ℕ} (t : Trial n) (d original : ℝ) : Prop :=
  |error (shift t d)-original| ≤ ‖(((d-t.contrast)/2 : ℝ) : Phase)‖ ∧
  (∃ z : Trial 1, z.contrast=t.contrast ∧ error z=0 ∧
    error (shift z d)-error z = ‖(((d-t.contrast)/2 : ℝ) : Phase)‖) ∧
  ∀ p : Protocol n,
    ((0:ℝ)∈feasible p 0 ∧ ∀ e ∈ feasible p (1/2), (1/4:ℝ)≤e) ↔
    (∀ s : ℝ, IsLeast (feasible p s) (‖(s:Phase)‖/2))

/-- The sharp uniform modulus for half-lift transport and the global endpoint
criterion for the attained least feasible radius on the full contrast circle. -/
theorem two_level_fit_radius_endpoints {n : ℕ} (t : Trial n) (d : ℝ) :
    radiusLaw t d (error t) := by
  exact ⟨two_sided t d,⟨sharp t.contrast,rfl,by simp [error,sharp,target],singleton_attains _ _⟩,full_circle⟩

end D5.S3.Observer.Conditioning.TwoLevelContrastRadius
