/- GID: D5/S3/Geometry/AngularReadouts/ClockWindowPulseMeans
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ClockWindowPulseMeans
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A normalized clock window preserves the two pulse means and uniform separation is sharp only for constant outputs. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
open Real
open scoped BigOperators

abbrev Phase := ℝ × ℝ

/-- A finite window of real weights summing to one, with arbitrary phase offsets. -/
structure Window where
  size : ℕ
  weight : Fin size → ℝ
  offset : Fin size → Phase
  normalized : ∑ i, weight i = 1

def first (p : Phase) : ℝ :=
  (cos p.1^2*cos (3*p.1))^2 + (sin p.1*sin (3*p.1))^2*cos p.2^2

def second (p : Phase) : ℝ :=
  (cos p.1*cos (2*p.1)^2)^2 + (sin (2*p.1)^2)^2*cos p.2^2

def output (w : Window) (f : Phase → ℝ) (p : Phase) : ℝ :=
  ∑ i, w.weight i * f (p+w.offset i)

/-- Successively average the two possible starting phases at each displacement. -/
def average : List Phase → (Phase → ℝ) → Phase → ℝ
  | [], f, p => f p
  | t::ts, f, p => (average ts f p + average ts f (p+t)) / 2

def grid : List Phase := [(π/2,0),(π/4,0),(π/8,0),(0,π/2)]

private theorem avg_const (ts : List Phase) (r : ℝ) (p : Phase) :
    average ts (fun _ => r) p = r := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih => simp only [average,ih]; ring

private theorem avg_shift (ts : List Phase) (f : Phase → ℝ) (q p : Phase) :
    average ts (fun z => f (z+q)) p = average ts f (p+q) := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih => simp only [average,ih]; rw [add_right_comm p t q]

private theorem avg_add (ts : List Phase) (f g : Phase → ℝ) (p : Phase) :
    average ts (fun z => f z+g z) p = average ts f p+average ts g p := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih => simp only [average,ih]; ring

private theorem avg_mul (ts : List Phase) (r : ℝ) (f : Phase → ℝ) (p : Phase) :
    average ts (fun z => r*f z) p = r*average ts f p := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih => simp only [average,ih]; ring

private theorem killed (ts : List Phase) (f : Phase → ℝ) (q : Phase)
    (hq : q ∈ ts) (hf : ∀ p, f (p+q) = -f p) (p : Phase) : average ts f p = 0 := by
  induction ts generalizing p with
  | nil => simp at hq
  | cons t ts ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · have hn : (fun z => f (z+q)) = (fun z => (-1:ℝ)*f z) := by funext z; rw [hf]; ring
      rw [average,← avg_shift,hn,avg_mul]; ring
    · simp [average,ih h]

private def wave (n : ℝ) (p : Phase) := cos (n*p.1)
private def xgrid : List Phase := [(π/2,0),(π/4,0),(π/8,0)]

private theorem cancel_wave (n d : ℝ) (k : ℕ) (hd : ((d,0):Phase) ∈ xgrid)
    (he : n*d = π + k*(2*π)) (p : Phase) : average xgrid (wave n) p = 0 := by
  apply killed _ _ (d,0) hd _ p
  intro z
  change cos (n*(z.1+d)) = -cos (n*z.1)
  rw [mul_add,he,←add_assoc,Real.cos_add_nat_mul_two_pi,Real.cos_add_pi]

private theorem reduced (x : ℝ) :
    (cos x^2*cos (3*x))^2 + (sin x*sin (3*x))^2/2 =
      5/16 + 5/32*cos (2*x) + 1/4*cos (4*x) + 1/16*cos (6*x) +
        3/16*cos (8*x) + 1/32*cos (10*x) ∧
    (cos x*cos (2*x)^2)^2 + (sin (2*x)^2)^2/2 =
      3/8 + 5/16*cos (2*x) + 5/32*cos (6*x) + 1/8*cos (8*x) + 1/32*cos (10*x) := by
  have h5 : cos (5*x) = 2*cos (3*x)*cos (2*x)-cos x := by
    rw [Real.two_mul_cos_mul_cos,show 3*x-2*x=x by ring,show 3*x+2*x=5*x by ring]; ring
  rw [show 10*x=2*(5*x) by ring,show 8*x=2*(2*(2*x)) by ring,show 6*x=2*(3*x) by ring,
      show 4*x=2*(2*x) by ring]
  simp only [Real.cos_two_mul,h5,Real.cos_three_mul,Real.sin_three_mul,Real.sin_two_mul]
  have h : sin x^2 = 1-cos x^2 := by linarith [Real.sin_sq_add_cos_sq x]
  constructor <;> ring_nf <;> simp only [show sin x^8=(sin x^2)^4 by ring,
    show sin x^6=(sin x^2)^3 by ring,show sin x^4=(sin x^2)^2 by ring,h] <;> ring

private theorem avg_append (l r : List Phase) (f : Phase → ℝ) (p : Phase) :
    average (l++r) f p = average l (average r f) p := by
  induction l generalizing p with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,average,ih]

private theorem mean_base (p : Phase) :
    average grid first p = 5/16 ∧ average grid second p = 3/8 := by
  have h2 := cancel_wave 2 (π/2) 0 (by simp [xgrid]) (by push_cast; ring) p
  have h4 := cancel_wave 4 (π/4) 0 (by simp [xgrid]) (by push_cast; ring) p
  have h6 := cancel_wave 6 (π/2) 1 (by simp [xgrid]) (by push_cast; ring) p
  have h8 := cancel_wave 8 (π/8) 0 (by simp [xgrid]) (by push_cast; ring) p
  have h10 := cancel_wave 10 (π/2) 2 (by simp [xgrid]) (by push_cast; ring) p
  have s1 : average [(0,π/2)] first = fun z : Phase =>
      5/16 + 5/32*wave 2 z + 1/4*wave 4 z + 1/16*wave 6 z +
        3/16*wave 8 z + 1/32*wave 10 z := by
    funext z
    simp only [average,first,Prod.fst_add,Prod.snd_add,add_zero,cos_add_pi_div_two]
    unfold wave
    linear_combination (reduced z.1).1 +
      ((sin z.1*sin (3*z.1))^2/2)*Real.sin_sq_add_cos_sq z.2
  have s2 : average [(0,π/2)] second = fun z : Phase =>
      3/8 + 5/16*wave 2 z + 5/32*wave 6 z + 1/8*wave 8 z + 1/32*wave 10 z := by
    funext z
    simp only [average,second,Prod.fst_add,Prod.snd_add,add_zero,cos_add_pi_div_two]
    unfold wave
    linear_combination (reduced z.1).2 +
      ((sin (2*z.1)^2)^2/2)*Real.sin_sq_add_cos_sq z.2
  change average (xgrid++[(0,π/2)]) first p = _ ∧ average (xgrid++[(0,π/2)]) second p = _
  rw [avg_append,avg_append,s1,s2]
  simp only [avg_add,avg_mul,avg_const,h2,h4,h6,h8,h10]
  constructor <;> ring

private theorem avg_output (w : Window) (ts : List Phase) (f : Phase → ℝ) (p : Phase) :
    average ts (output w f) p = ∑ i, w.weight i * average ts f (p+w.offset i) := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    simp only [average,ih,div_eq_mul_inv]
    rw [show (fun i : Fin w.size => w.weight i * average ts f (p+t+w.offset i)) =
        (fun i : Fin w.size => w.weight i * average ts f (p+w.offset i+t)) by
      funext i; rw [add_right_comm]]
    simp only [←mul_assoc,mul_add]
    rw [←Finset.sum_mul,Finset.sum_add_distrib]

private theorem window_means (w : Window) (p : Phase) :
    average grid (output w first) p = 5/16 ∧ average grid (output w second) p = 3/8 := by
  rw [avg_output,avg_output]
  constructor
  · simp_rw [(mean_base _).1]; rw [←Finset.sum_mul,w.normalized,one_mul]
  · simp_rw [(mean_base _).2]; rw [←Finset.sum_mul,w.normalized,one_mul]

private theorem avg_le (ts : List Phase) (f : Phase → ℝ) (a : ℝ) (ha : ∀ p, f p ≤ a)
    (p : Phase) : average ts f p ≤ a := by
  induction ts generalizing p with
  | nil => exact ha p
  | cons t ts ih => simpa only [average] using (show (average ts f p+average ts f (p+t))/2 ≤ a by
      linarith [ih p,ih (p+t)])

private theorem avg_strict (ts : List Phase) (f : Phase → ℝ) (a : ℝ) (ha : ∀ p, f p ≤ a)
    (p : Phase) (hp : f p < a) : average ts f p < a := by
  induction ts generalizing p with
  | nil => exact hp
  | cons t ts ih => rw [average]; linarith [ih p hp, avg_le ts f a ha (p+t)]

private theorem attains (f : Phase → ℝ) (a : ℝ) (hf : Continuous f)
    (mean : ∀ p, average grid f p = a) : ∃ p, f p = a := by
  have lo : ∃ p, f p ≤ a := by
    by_contra! h
    have hneg : ∀ p, (-1:ℝ)*f p ≤ -a := fun p => by linarith [h p]
    have z := avg_strict grid (fun p => (-1:ℝ)*f p) (-a) hneg 0 (by linarith [h 0])
    rw [avg_mul,mean] at z; linarith
  have hi : ∃ p, a ≤ f p := by
    by_contra! h
    have z := avg_strict grid f a (fun p => (h p).le) 0 (h 0)
    rw [mean] at z; linarith
  obtain ⟨p,hp⟩ := lo
  obtain ⟨q,hq⟩ := hi
  exact intermediate_value_univ p q hf ⟨hp,hq⟩

/-- The instrument reports both windowed response functions. -/
def readings (w : Window) (p : Phase) : ℝ × ℝ := (output w first p, output w second p)

/-- Mean the two observed squared presets at each clock offset before weighting. -/
def presetOutput (w : Window) (m k : ℝ → ℝ) (p : Phase) : ℝ :=
  ∑ i, let z := p+w.offset i
       let d := k z.1 * cos z.2
       w.weight i * (((m z.1+d)^2+(m z.1-d)^2)/2)

def ProfileLaw (w : Window) (p : Phase) (r : ℝ × ℝ) : Prop :=
  r = (presetOutput w (fun x => cos x^2*cos (3*x)) (fun x => sin x*sin (3*x)) p,
    presetOutput w (fun x => cos x*cos (2*x)^2) (fun x => sin (2*x)^2) p) ∧
  (average grid (output w first) p = 5/16 ∧ average grid (output w second) p = 3/8) ∧
  (∃ u v, output w first u=5/16 ∧ output w second v=3/8 ∧
    |output w first u-output w second v| = 1/16) ∧
  ((∀ u v, 1/16 ≤ |output w first u-output w second v|) → r = (5/16,3/8)) ∧
  ((∀ u v, 1/16 ≤ |output w first u-output w second v|) ↔
    ∀ z, readings w z = (5/16,3/8))

private theorem rig (f g : Phase → ℝ) (hf : Continuous f) (hg : Continuous g)
    (fm : ∀ p, average grid f p = 5/16) (gm : ∀ p, average grid g p = 3/8)
    (p : Phase) :
    (∃ u v, f u=5/16 ∧ g v=3/8 ∧ |f u-g v| = 1/16) ∧
    ((∀ u v, 1/16 ≤ |f u-g v|) → (f p,g p) = (5/16,3/8)) := by
  obtain ⟨a,ha⟩ := attains f (5/16) hf fm
  obtain ⟨b,hb⟩ := attains g (3/8) hg gm
  refine ⟨⟨a,b,ha,hb,by rw [ha,hb]; norm_num⟩,?_⟩
  intro sep
  have order : ∀ u v, f u + 1/16 ≤ g v := by
    intro u v
    have sign : f u - g v ≤ 0 := by
      by_contra! h
      let delta := fun z : Phase × Phase => f z.1-g z.2
      have hc : Continuous delta := (hf.comp continuous_fst).sub (hg.comp continuous_snd)
      have zl : delta (a,b) ≤ 0 := by change f a-g b ≤ 0; rw [ha,hb]; norm_num
      obtain ⟨z,hz⟩ := intermediate_value_univ (a,b) (u,v) hc ⟨zl,h.le⟩
      change f z.1-g z.2 = 0 at hz
      have impossible := sep z.1 z.2
      rw [hz,abs_zero] at impossible
      norm_num at impossible
    have bound := sep u v
    rw [abs_of_nonpos sign] at bound
    linarith
  have allF : ∀ z, f z ≤ 5/16 := fun z => by linarith [order z b,hb]
  have allG : ∀ z, (-1:ℝ)*g z ≤ -(3/8) := fun z => by linarith [order a z,ha]
  have pf : f p = 5/16 := by
    refine le_antisymm (allF p) ?_
    by_contra! h
    have z := avg_strict grid f (5/16) allF p h
    rw [fm] at z; linarith
  have pg : g p = 3/8 := by
    apply le_antisymm _ (by linarith [allG p])
    by_contra! h
    have z := avg_strict grid (fun z => (-1:ℝ)*g z) (-(3/8)) allG p (by linarith)
    rw [avg_mul,gm] at z; linarith
  rw [pf,pg]

/-- Every finite normalized window admits two independent starting phases whose
outputs differ by 1/16. A uniform separation of this size forces both outputs
to be constant at their respective phase means. -/
theorem window_separation (w : Window) (p : Phase) : ProfileLaw w p (readings w p) := by
  refine ⟨?_,window_means w p,?_⟩
  · apply Prod.ext
    · unfold readings output first presetOutput
      dsimp
      apply Finset.sum_congr rfl
      intro i _
      ring
    · unfold readings output second presetOutput
      dsimp
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hf : Continuous (output w first) := by unfold output first; fun_prop
  have hg : Continuous (output w second) := by unfold output second; fun_prop
  have rigidity := rig _ _ hf hg (fun z => (window_means w z).1) (fun z => (window_means w z).2)
  refine ⟨(rigidity p).1,(rigidity p).2,fun sep z => (rigidity z).2 sep,?_⟩
  intro constant u v
  have hu := congrArg Prod.fst (constant u)
  have hv := congrArg Prod.snd (constant v)
  change output w first u = 5/16 at hu
  change output w second v = 3/8 at hv
  rw [hu,hv]
  norm_num

end D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
