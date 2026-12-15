import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import NativeSlotCompression
namespace NativeSlotArcLimit
open Real NativeSlotOffset NativeSlotAllAngles NativeSlotCycle NativeSlotFourier
open NativeSlotCompression Filter Topology
noncomputable section

def path : List ℝ → V → V
  | [], v => v
  | t :: ts, v => path ts (move t v)

def gain (ts : List ℝ) := (ts.map fun t => cos (9*t)).prod
def energy (ts : List ℝ) := (ts.map fun t => t^2).sum

theorem component (t : ℝ) (v : V) :
    dot (move t v) alt / 18 = cos (9*t) * (dot v alt / 18) := by
  have h := congrFun (back (rot t (coeff v,0))) (.inl true)
  change coeff (move t v) _ = _ at h
  simpa [coeff,vec,weight,rot,turn] using h

theorem formula (ts : List ℝ) (v : V) :
    path ts v - move ts.sum v =
    ((gain ts - cos (9*ts.sum))*(dot v alt/18)) • alt := by
  induction ts generalizing v with
  | nil =>
    have h : move 0 v = v := by unfold move; rw [unitRot]; exact recover v
    simp [path,gain,h]
  | cons t ts ih =>
    rw [path,List.sum_cons,add_comm t,← sub_add_sub_cancel _ (move ts.sum (move t v)),
      ih,defect,component,← add_smul]
    congr 1
    simp only [gain,List.map_cons,List.prod_cons,mul_add,cos_add]
    ring

theorem bound (ts : List ℝ) : |gain ts - 1| ≤ 81/2 * energy ts := by
  induction ts with
  | nil => simp [gain,energy]
  | cons t ts ih =>
    have e : |cos (9*t)-1| ≤ 81/2*t^2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := 9*t)]
    change |cos (9*t)*gain ts - 1| ≤ 81/2 * (t^2 + energy ts)
    rw [show cos (9*t)*gain ts - 1 = (cos (9*t)-1) + cos (9*t)*(gain ts-1) by ring,
      mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add e ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ih)

theorem limit (p : ℕ → List ℝ) (T : ℝ) (v : V) (total : ∀ n, (p n).sum = T)
    (small : Tendsto (fun n => energy (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => path (p n) v) atTop
      (𝓝 (move T v + ((1 - cos (9*T))*(dot v alt/18)) • alt)) := by
  have g : Tendsto (fun n => gain (p n)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := small.const_mul (81/2 : ℝ)
    rw [mul_zero] at h
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact bound _) h
  have e (n : ℕ) : path (p n) v = move T v +
      ((gain (p n)-cos (9*T))*(dot v alt/18)) • alt := by
    have h := formula (p n) v
    rw [total n] at h
    exact (sub_eq_iff_eq_add'.mp h)
  simp_rw [e]
  exact tendsto_const_nhds.add (((g.sub_const _).mul_const _).smul tendsto_const_nhds)

theorem slot (p : ℕ → List ℝ) (v : V) (total : ∀ n, (p n).sum = π/9)
    (small : Tendsto (fun n => energy (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => path (p n) v) atTop
      (𝓝 (step v + (2*(dot v alt/18)) • alt)) := by
  have h := limit p _ v total small
  rw [show 9*(π/9)=π by ring,cos_pi,show (1:ℝ)- -1 = 2 by norm_num,
    show move (π/9) v = step v from allSlots v 0] at h
  exact h

theorem mesh (p : ℕ → List ℝ) (δ : ℕ → ℝ) (T : ℝ) (total : ∀ n, (p n).sum = T)
    (fine : Tendsto δ atTop (𝓝 0)) (h : ∀ n, ∀ t ∈ p n, 0 ≤ t ∧ t ≤ δ n) :
    Tendsto (fun n => energy (p n)) atTop (𝓝 0) := by
  have e (d : ℝ) (ts : List ℝ) (a : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ d) :
      0 ≤ energy ts ∧ energy ts ≤ d * ts.sum := by
    induction ts with
    | nil => simp [energy]
    | cons t ts ih =>
      obtain ⟨b,c⟩ := a t (by simp)
      obtain ⟨u,w⟩ := ih (fun x hx => a x (by simp [hx]))
      change 0 ≤ t^2 + energy ts ∧ t^2 + energy ts ≤ d*(t+ts.sum)
      rw [mul_add,sq]
      exact ⟨add_nonneg (mul_self_nonneg _) u,add_le_add (mul_le_mul_of_nonneg_right c b) w⟩
  have g := fine.mul_const T
  rw [zero_mul] at g
  exact squeeze_zero (fun n => (e _ _ (h n)).1)
    (fun n => by simpa only [total] using (e _ _ (h n)).2) g

#print axioms mesh
#print axioms slot
#print axioms formula
#print axioms bound
#print axioms limit
end
end NativeSlotArcLimit
