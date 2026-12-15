import NativeSlotLimitCollision
import Mathlib.Tactic.FieldSimp
namespace NativeSlotRawCollision
open NativeSlotCollision NativeSlotLimitCollision
noncomputable section

structure Samples where
  center : ℝ
  left : V
  right : V

def observe (t : ℝ) (x : Samples) : V := fun i =>
  (x.left i + x.right i - 2*x.center)/t

def allowed (e : ℝ) (x w : Samples) :=
  |w.center-x.center| ≤ e ∧ ∀ i, |w.left i-x.left i| ≤ e ∧ |w.right i-x.right i| ≤ e

theorem equivalent (t r : ℝ) (pt : 0 < t) (x : Samples) (z : V) :
    (∃ w, allowed (r*t) x w ∧ observe t w = z) ↔ Reach r (observe t x) z := by
  constructor
  · rintro ⟨w,⟨a,b⟩,rfl⟩
    have scale (v : ℝ) (l : |v| ≤ r*t) : |v/t| ≤ r := by
      rwa [abs_div,abs_of_pos pt,div_le_iff₀ pt]
    refine ⟨(w.center-x.center)/t,fun i => (w.left i-x.left i)/t,
      fun i => (w.right i-x.right i)/t,scale _ a,fun i =>
      ⟨scale _ (b i).1,scale _ (b i).2,?_⟩⟩
    unfold observe
    ring
  rintro ⟨c,a,b,h,l⟩
  refine ⟨⟨x.center+c*t,fun i => x.left i+a i*t,fun i => x.right i+b i*t⟩,?_,?_⟩
  · have scale (u v : ℝ) (m : |v| ≤ r) : |u+v*t-u| ≤ r*t := by
      rw [add_sub_cancel_left,abs_mul,abs_of_pos pt]
      exact mul_le_mul_of_nonneg_right m pt.le
    exact ⟨scale _ _ h,fun i => ⟨scale _ _ (l i).1,scale _ _ (l i).2.1⟩⟩
  funext i
  rw [(l i).2.2]
  simp only [observe]
  field_simp
  ring

variable {I : Type}
def Reliable (f : I → ℝ → Samples) (hit : I → Fin 18 → Prop) (r : ℝ) :=
  ∃ D : ℝ → V → Fin 18 → Prop, ∀ u, ∃ d : ℝ, 0 < d ∧
    ∀ t : ℝ, 0 < t → t < d → ∀ w, allowed (r*t) (f u t) w →
      ∀ k, D t (observe t w) k ↔ hit u k

theorem transfer (f : I → ℝ → Samples) (hit : I → Fin 18 → Prop) (r : ℝ) :
    Reliable f hit r ↔ Dynamic (fun u t => observe t (f u t)) hit r := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨D,?_⟩
    intro u
    obtain ⟨d,p,l⟩ := h u
    refine ⟨d,p,?_⟩
    intro t pt ht z hz
    obtain ⟨w,b,rfl⟩ := (equivalent t r pt (f u t) z).mpr hz
    exact l t pt ht w b
  rintro ⟨D,h⟩
  refine ⟨D,?_⟩
  intro u
  obtain ⟨d,p,l⟩ := h u
  exact ⟨d,p,fun t pt ht w b =>
    l t pt ht _ ((equivalent t r pt (f u t) _).mp ⟨w,b,rfl⟩)⟩

theorem exactBound (f : I → ℝ → Samples) (g : I → V) (hit : I → Fin 18 → Prop)
    (a : Approaches (fun u t => observe t (f u t)) g) (R : ℝ) (p : 0 ≤ R) :
    (∀ s, 0 ≤ s → Reliable f hit s → s ≤ R) ↔
    ∀ s > R, ∃ u v, Close s (g u) (g v) ∧ ∃ k, ¬(hit u k ↔ hit v k) := by
  simp only [transfer]
  exact limitCriterion hit a R p

#print axioms equivalent
#print axioms exactBound
end
end NativeSlotRawCollision
