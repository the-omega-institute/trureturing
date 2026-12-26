/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax
   mirror-E: none(waiver:finite-fibre-decision-theory)
   anchors: []
   utility: none
   digest: Sharp finite-support reconstruction deficiency under a deterministic coarsening. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
open scoped BigOperators
namespace FiniteFibreMinimax
variable {A B : Type*} [Fintype A] [DecidableEq B]
def fibre (f : A → B) (b : B) : Finset A := Finset.univ.filter (fun a => f a = b)
def count (f : A → B) (b : B) : ℚ := (fibre f b).card
def row (f : A → B) (b : B) (a : A) : ℚ :=
  if f a = b then 1 / count f b else 0
theorem count_pos (f : A → B) (hf : Function.Surjective f) (b : B) : 0 < count f b := by
  obtain ⟨a,ha⟩ := hf b
  have h : (fibre f b).Nonempty := ⟨a, by simp [fibre,ha]⟩
  unfold count
  exact_mod_cast h.card_pos
theorem row_nonneg (f : A → B) (hf : Function.Surjective f) (b : B) (a : A) :
    0 ≤ row f b a := by
  by_cases h : f a = b
  · simp [row,h,(count_pos f hf b).le]
  · simp [row,h]
theorem row_sum (f : A → B) (hf : Function.Surjective f) (b : B) :
    ∑ a, row f b a = 1 := by
  unfold row
  rw [← Finset.sum_filter]
  change (∑ _a ∈ fibre f b, 1 / count f b) = 1
  rw [Finset.sum_const, nsmul_eq_mul]
  change count f b * (1 / count f b) = 1
  field_simp [(count_pos f hf b).ne']
theorem row_zero (f : A → B) (a : A) (b : B) (h : f a ≠ b) :
  row f b a = 0 := by simp [row,h]
theorem lower (f : A → B) (hf : Function.Surjective f) (b : B)
    (K : B → A → ℚ) (hn : ∀ b a, 0 ≤ K b a) (hs : ∀ b, ∑ a, K b a = 1) :
    ∃ a, f a = b ∧ 1 - 1 / count f b ≤ 1 - K (f a) a := by
  obtain ⟨a,ha⟩ := hf b
  have hne : (fibre f b).Nonempty := ⟨a, by simp [fibre,ha]⟩
  have hle : ∑ a ∈ fibre f b, K b a ≤ 1 := by
    rw [← hs b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn b i)
  by_contra! h
  have hl : ∀ a ∈ fibre f b, 1 / count f b < K b a := by
    intro i hi
    have he : f i = b := (Finset.mem_filter.mp hi).2
    have hh := h i he
    rw [he] at hh
    linarith
  have hx := Finset.sum_lt_sum_of_nonempty hne hl
  rw [Finset.sum_const,nsmul_eq_mul] at hx
  change count f b * (1 / count f b) < _ at hx
  have hc : count f b * (1 / count f b) = 1 := by field_simp [(count_pos f hf b).ne']
  rw [hc] at hx
  linarith
theorem upper (f : A → B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c, count f c ≤ count f b) (a : A) :
    1 - row f (f a) a ≤ 1 - 1 / count f b := by
  have he : row f (f a) a = 1 / count f (f a) := by simp [row]
  rw [he]
  have h := (div_le_div_iff₀ (count_pos f hf b) (count_pos f hf (f a))).2
     (by simpa using hm (f a) : (1:ℚ) * count f (f a) ≤ 1 * count f b)
  linarith
theorem sharp (f : A → B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c, count f c ≤ count f b) :
   (∃ K : B → A → ℚ, (∀ c a, 0 ≤ K c a) ∧ (∀ c, ∑ a, K c a = 1) ∧
       (∀ a, 1 - K (f a) a ≤ 1 - 1/count f b)) ∧
   (∀ K : B → A → ℚ, (∀ c a, 0 ≤ K c a) → (∀ c, ∑ a, K c a = 1) →
       ∃ a, 1 - 1/count f b ≤ 1 - K (f a) a) := by
  constructor
  · exact ⟨row f,row_nonneg f hf,row_sum f hf,upper f hf b hm⟩
  · intro K hn hs
    obtain ⟨a,_,hh⟩ := lower f hf b K hn hs
    exact ⟨a,hh⟩
theorem mixture_expected (f : A → B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c, count f c ≤ count f b) (p : A → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a = 1) :
    ∑ a,p a*(1-row f (f a) a) ≤ 1 - 1/count f b := by
  calc
    _ ≤ ∑ a,p a*(1 - 1/count f b) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (upper f hf b hm a) (hp a)
    _ = _ := by rw [← Finset.sum_mul, hs,one_mul]
#print axioms count_pos
#print axioms row_nonneg
#print axioms row_sum
#print axioms row_zero
#print axioms lower
#print axioms upper
#print axioms sharp
#print axioms mixture_expected
def prediction (f : A → B) (p : A → ℚ) (a : A) : ℚ :=
  ∑ x, p x * row f (f x) a
theorem prediction_mass (f : A → B) (hf : Function.Surjective f)
    (p : A → ℚ) (hs : ∑ a,p a = 1) : ∑ a, prediction f p a = 1 := by
  unfold prediction
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,row_sum f hf,mul_one]
  exact hs
theorem prediction_tv (f : A → B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c,count f c ≤ count f b) (p : A → ℚ)
    (hp : ∀ a,0 ≤ p a) (hs : ∑ a,p a = 1) :
    (∑ a, |p a-prediction f p a|)/2 ≤ 1 - 1/count f b := by
  have hM : 1 ≤ count f b := by
    have hc := count_pos f hf b
    unfold count at hc ⊢
    have hnat : 0 < (fibre f b).card := by exact_mod_cast hc
    exact_mod_cast (Nat.succ_le_of_lt hnat)
  have hsmall (a : A) : p a/count f b ≤ p a := by
    rw [div_le_iff₀ (count_pos f hf b)]
    exact le_mul_of_one_le_right (hp a) hM
  have hpred (a : A) : p a/count f b ≤ prediction f p a := by
    have hu := upper f hf b hm a
    calc
      p a/count f b = p a*(1/count f b) := by ring
      _ ≤ p a*row f (f a) a := mul_le_mul_of_nonneg_left (by linarith) (hp a)
      _ ≤ _ := Finset.single_le_sum (fun x _ => mul_nonneg (hp x) (row_nonneg f hf (f x) a)) (Finset.mem_univ a)
  have hpoint (a : A) : |p a-prediction f p a| ≤ p a+prediction f p a-2*(p a/count f b) := by
    rw [abs_le]
    constructor
    · linarith [hsmall a]
    · linarith [hpred a]
  have hh := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpoint a)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,prediction_mass f hf p hs] at hh
  simp_rw [← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul,hs,one_mul] at hh
  simp only [one_div]
  linarith
#print axioms prediction_mass
#print axioms prediction_tv
/-- The total variation distance from a point law equals its missed mass. -/
theorem point_tv [DecidableEq A] (a : A) (q : A → ℚ)
    (hn : ∀ x, 0 ≤ q x) (hs : ∑ x,q x = 1) :
    (∑ x, |(if x = a then 1 else 0) - q x|)/2 = 1 - q a := by
  have hqa : q a ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ a)
  have herase (x : A) (hx : x ∈ Finset.univ.erase a) :
      |(if x = a then 1 else 0) - q x| = q x := by
    have hne := (Finset.mem_erase.mp hx).1
    simp [hne,abs_of_nonneg (hn x)]
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset A))
    (f := q) (Finset.mem_univ a)
  have habs := Finset.sum_erase_add (s := (Finset.univ : Finset A))
    (f := fun x => |(if x = a then 1 else 0) - q x|) (Finset.mem_univ a)
  rw [Finset.sum_congr rfl herase] at habs
  have he : |(if a = a then 1 else 0) - q a| = 1-q a := by
    simp [abs_of_nonneg (sub_nonneg.mpr hqa)]
  rw [he] at habs
  rw [hs] at hsum
  linarith
theorem sharp_tv_lower [DecidableEq A] (f : A → B)
    (hf : Function.Surjective f) (b : B) (K : B → A → ℚ)
    (hn : ∀ b a, 0 ≤ K b a) (hs : ∀ b, ∑ a,K b a = 1) :
    ∃ a, f a = b ∧ 1-1/count f b ≤
      (∑ x, |(if x=a then 1 else 0)-K (f a) x|)/2 := by
  obtain ⟨a,ha,hh⟩ := lower f hf b K hn hs
  exact ⟨a,ha,by rw [point_tv a (K (f a)) (hn (f a)) (hs (f a))]; exact hh⟩
#print axioms point_tv
#print axioms sharp_tv_lower

section Lift
variable {W : Type*} [Fintype W] [DecidableEq A]
def liftDist (g : W → A) (p : A → ℚ) (w : W) : ℚ :=
  ∑ a, p a * row g a w
theorem liftDist_at (g : W → A) (p : A → ℚ) (w : W) :
    liftDist g p w = p (g w) * (1 / count g (g w)) := by
  unfold liftDist
  rw [Finset.sum_eq_single (g w)]
  · simp [row]
  · intro a _ ha
    rw [row_zero g w a (Ne.symm ha),mul_zero]
  · simp
theorem liftDist_mass (g : W → A) (hg : Function.Surjective g)
    (p : A → ℚ) : ∑ w,liftDist g p w = ∑ a,p a := by
  unfold liftDist
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,row_sum g hg,mul_one]
/-- Uniform fibre lifting is an isometry for total variation, including signed laws. -/
theorem liftDist_tv (g : W → A) (hg : Function.Surjective g) (p q : A → ℚ) :
    (∑ w, |liftDist g p w-liftDist g q w|)/2 = (∑ a, |p a-q a|)/2 := by
  have he (w : W) : |liftDist g p w-liftDist g q w| =
      liftDist g (fun a => |p a-q a|) w := by
    rw [liftDist_at,liftDist_at,liftDist_at,← sub_mul,abs_mul,
      abs_of_nonneg (div_nonneg (by norm_num : (0:ℚ) ≤ 1) (count_pos g hg (g w)).le)]
  simp_rw [he]
  rw [liftDist_mass g hg]
/-- Class mixtures lifted to raw words have exactly the same finite coarsening upper bound. -/
theorem lifted_prediction_tv (g : W → A) (hg : Function.Surjective g)
    (f : A → B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c,count f c ≤ count f b) (p : A → ℚ)
    (hp : ∀ a,0 ≤ p a) (hs : ∑ a,p a = 1) :
    (∑ w, |liftDist g p w-liftDist g (prediction f p) w|)/2 ≤ 1 - 1/count f b := by
  rw [liftDist_tv g hg]
  exact prediction_tv f hf b hm p hp hs
#print axioms liftDist_at
#print axioms liftDist_mass
#print axioms liftDist_tv
#print axioms lifted_prediction_tv
end Lift

section Push
variable {W : Type*} [Fintype W] [DecidableEq A]
def pushDist (g : W → A) (p : W → ℚ) (a : A) : ℚ :=
  ∑ w ∈ fibre g a, p w
omit [Fintype A] in
theorem pushDist_nonneg (g : W → A) (p : W → ℚ) (hp : ∀ w,0 ≤ p w)
    (a : A) : 0 ≤ pushDist g p a :=
  Finset.sum_nonneg fun w _ => hp w
theorem pushDist_mass (g : W → A) (p : W → ℚ) : ∑ a,pushDist g p a = ∑ w,p w := by
  unfold pushDist fibre
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (g w)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp
theorem pushDist_tv_le (g : W → A) (p q : W → ℚ) :
    (∑ a, |pushDist g p a-pushDist g q a|)/2 ≤ (∑ w, |p w-q w|)/2 := by
  have h (a : A) : |pushDist g p a-pushDist g q a| ≤ pushDist g (fun w => |p w-q w|) a := by
    unfold pushDist
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hh := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => h a)
  rw [pushDist_mass] at hh
  linarith
theorem push_lift (g : W → A) (hg : Function.Surjective g) (p : A → ℚ) :
    pushDist g (liftDist g p)=p := by
  funext a
  unfold pushDist
  have h (w : W) (hw : w ∈ fibre g a) : liftDist g p w = p a*(1/count g a) := by
    rw [liftDist_at, (Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]
  change count g a*(p a*(1/count g a))=p a
  field_simp [(count_pos g hg a).ne']
/-- Raw-word minimax lower bound: no decoder, even a nonuniform within-class
    one, can beat the exact missing fibre mass for a uniformly lifted hidden point. -/
theorem raw_sharp_tv_lower (g : W → A) (hg : Function.Surjective g)
    (f : A → B) (hf : Function.Surjective f) (b : B)
    (K : B → W → ℚ) (hn : ∀ b w,0 ≤ K b w) (hs : ∀ b,∑ w,K b w=1) :
    ∃ a, f a=b ∧ 1-1/count f b ≤
      (∑ w, |liftDist g (fun x => if x=a then 1 else 0) w-K (f a) w|)/2 := by
  let L : B → A → ℚ := fun c => pushDist g (K c)
  have hLn : ∀ c a,0 ≤ L c a := fun c a => pushDist_nonneg g (K c) (hn c) a
  have hLs (c : B) : ∑ a,L c a=1 := by
    change ∑ a,pushDist g (K c) a=1
    rw [pushDist_mass,hs]
  obtain ⟨a,ha,h⟩ := sharp_tv_lower f hf b L hLn hLs
  refine ⟨a,ha,h.trans ?_⟩
  have hh := pushDist_tv_le g (liftDist g (fun x => if x=a then 1 else 0)) (K (f a))
  rw [push_lift g hg] at hh
  exact hh
#print axioms pushDist_nonneg
#print axioms pushDist_mass
#print axioms pushDist_tv_le
#print axioms push_lift
#print axioms raw_sharp_tv_lower
end Push
end FiniteFibreMinimax
