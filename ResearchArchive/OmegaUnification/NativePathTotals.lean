import NativeFourAxis
import NativeWordBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace NativeWords
noncomputable section
open Real

def arc (t u v : ℝ) (f : List Int) :=
  arccos (evalForm t u v f / (1+t^2+u^2+v^2))

def actual (w : List Nat) (t u v : ℝ) :=
  ((readings (point start t u v) w).map
    (fun d => arccos (d / (1+t^2+u^2+v^2)))).sum

theorem split_rows (l : List (List Int)) (F : List Int → ℝ) :
    (l.map F).sum =
      ((l.filter (fun f => f.head? != some 2)).map F).sum +
      ((l.filter (fun f => f.head? == some 2)).map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a.head? = some 2 <;> simp [h,ih] <;> ring

theorem actual_split (w : List Nat) (hw : w ∈ [w0,w1,w2]) (t u v : ℝ) :
    actual w t u v = arc t u v plus + arc t u v minus +
      ((outer w).map (arc t u v)).sum := by
  rw [actual,three_readings w hw,List.map_map]
  change ((walk start w).map (arc t u v)).sum = _
  rw [split_rows]
  exact congrArg (· + ((outer w).map (arc t u v)).sum) (common_inner w hw _)

def lin (u v : ℝ) (p : List Int) := ((p[2]! : ℝ)*u + p[3]!*v)/4

theorem sum_lin (l : List (List Int)) (u v : ℝ) :
    (l.map (lin u v)).sum =
      ((((l.map (fun f => f[2]!)).sum : Int) : ℝ)*u +
        (((l.map (fun f => f[3]!)).sum : Int) : ℝ)*v)/4 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.cast_add]
    unfold lin
    ring

theorem word_gradients (u v : ℝ) :
    ((outer w0).map (lin u v)).sum = u-2*v ∧
    ((outer w1).map (lin u v)).sum = -2*u-v ∧
    ((outer w2).map (lin u v)).sum = 2*u+3*v := by
  have h0 : (total w0 2,total w0 3) = (4,-8) := congrArg (fun p => p.2.2.2) first_word
  have h1 : (total w1 2,total w1 3) = (-8,-4) := congrArg (fun p => p.2.2.2) second_word
  have h2 : (total w2 2,total w2 3) = (8,12) := congrArg (fun p => p.2.2.2) third_word
  simp only [Prod.mk.injEq,total] at h0 h1 h2
  simp only [sum_lin,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  norm_num
  constructor
  · ring
  constructor <;> ring

theorem residual_sum (l : List (List Int)) (a b L : List Int → ℝ) (d : ℝ)
    (h : ∀ f ∈ l, |1024*(a f-b f-L f)| ≤ 10*d) :
    |1024*((l.map a).sum-(l.map b).sum-(l.map L).sum)| ≤ l.length*(10*d) := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have hf := h f (by simp)
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [abs_le] at hf ht ⊢
    constructor <;> linarith

theorem path_residual (w : List Nat) (hw : w ∈ [w0,w1,w2])
    (t y z r s u v d : ℝ)
    (h : ∀ f ∈ outer w, |1024*(arc t y z f-arc t r s f-lin u v f)| ≤ 10*d) :
    |1024*(actual w t y z-actual w t r s -
      ((arc t y z plus + arc t y z minus)-(arc t r s plus + arc t r s minus)) -
      ((outer w).map (lin u v)).sum)| ≤ 70*d := by
  have hl : (outer w).length = 7 := by
    simp at hw
    rcases hw with rfl | rfl | rfl
    · exact congrArg Prod.fst first_word
    · exact congrArg Prod.fst second_word
    · exact congrArg Prod.fst third_word
  have ht := residual_sum _ _ _ _ _ h
  rw [hl,abs_le] at ht
  norm_num at ht
  rw [actual_split w hw, actual_split w hw, abs_le]
  constructor <;> linarith

def triple (t y z : ℝ) : Fin 3 → ℝ
  | 0 => actual w0 t y z
  | 1 => actual w1 t y z
  | _ => actual w2 t y z

theorem paired_error (a b p l m d : ℝ)
    (ha : |1024*(a-p-l)| ≤ 70*d) (hb : |1024*(b-p-m)| ≤ 70*d) :
    1024^2*((a-b)-(l-m))^2 ≤ 140^2*d^2 := by
  rw [abs_le] at ha hb
  have ht := NativeFourAxis.square_cap (1024*((a-b)-(l-m))) (140*d)
    (by linarith) (by linarith)
  linarith

open NativeFourAxis

theorem concrete_joint (t Y Z R S x y z r s δ k d c : ℝ)
    (hd : 0 ≤ δ) (hk : 0 ≤ x^3+k^3) (hc : y^2+z^2 = r^2+s^2)
    (hn : (y-r)^2+(z-s)^2 ≤ (Y-R)^2+(Z-S)^2)
    (hs : 3*c^2 = 4) (hD : d^2 = (Y-R)^2+(Z-S)^2)
    (hb : ∀ w ∈ [w0,w1,w2], ∀ f ∈ outer w,
      |1024*(arc t Y Z f-arc t R S f-lin (c*(Y-R)) (c*(Z-S)) f)| ≤ 10*d)
    (ha : compatible (triple t Y Z) (triple t R S) δ)
    (hv : compatible (volumes x y z) (fun i => -volumes x r s i) (x^3+k^3)) :
    25*(y^2+z^2) ≤ 18*δ^2+50*k^2 := by
  refine joint_from_remainder _ _ x y z r s δ k (Y-R) (Z-S) c hd hk hc hn hs ?_ ha hv
  have h (w) (hw : w ∈ [w0,w1,w2]) := path_residual w hw t Y Z R S
    (c*(Y-R)) (c*(Z-S)) d (hb w hw)
  have h0 := h w0 (by simp)
  have h1 := h w1 (by simp)
  have h2 := h w2 (by simp)
  obtain ⟨g0,g1,g2⟩ := word_gradients (c*(Y-R)) (c*(Z-S))
  rw [g0] at h0
  rw [g1] at h1
  rw [g2] at h2
  have e1 := paired_error _ _ _ _ _ _ h1 h0
  have e2 := paired_error _ _ _ _ _ _ h2 h0
  rw [hD] at e1 e2
  simp only [triple]
  linarith only [e1,e2]

#print axioms concrete_joint
#print axioms paired_error
#print axioms residual_sum
#print axioms path_residual
#print axioms word_gradients
#print axioms split_rows
#print axioms actual_split
#print axioms sum_lin
end
end NativeWords
