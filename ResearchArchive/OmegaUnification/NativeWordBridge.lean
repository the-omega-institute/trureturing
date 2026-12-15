import NativeWords
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Linarith

namespace NativeWords
open scoped Quaternion RealInnerProductSpace
noncomputable section

def lift (q : Q) : ℍ := ⟨q.a,q.b,q.c,q.d⟩
def half (q : Q) : ℍ := (1/2 : ℝ) • lift q

theorem lift_mul (x y : Q) : lift (mul x y) = lift x * lift y := by
  ext <;> simp [lift,mul] <;> ring

theorem inner_half (x y : Q) : ⟪half x,half y⟫ = (dot x y : ℝ)/4 := by
  rw [half,half,real_inner_smul_left,real_inner_smul_right,Quaternion.inner_def]
  simp [lift,dot]
  ring

def act (n : Nat) (u : ℍ) := half (gate n).1 * u * star (half (gate n).2)

theorem step_real (n : Nat) (x : Q) (h : exactStep n x = true) :
    half (step n x) = act n (half x) := by
  have eq : raw n x = ⟨4*(step n x).a,4*(step n x).b,4*(step n x).c,4*(step n x).d⟩ :=
    of_decide_eq_true h
  have h1 : lift (raw n x) = (4 : ℝ) • lift (step n x) := by
    rw [eq]
    ext <;> simp [lift]
  have h2 : lift (raw n x) = lift (gate n).1 * lift x * star (lift (gate n).2) := by
    simp only [raw,lift_mul]
    congr 1
    ext <;> simp [lift]
  unfold act half
  have hc (u : ℍ) : star ((1/2 : ℝ) • u) = (1/2 : ℝ) • star u := by
    ext <;> simp
  simp only [hc, smul_mul_assoc, mul_smul_comm, ← h2, h1]
  simp only [smul_smul]
  norm_num

theorem half_unit (x : Q) (h : dot x x = 4) : ‖half x‖ = 1 := by
  have hh := inner_half x x
  rw [h, real_inner_self_eq_norm_sq] at hh
  norm_num at hh
  exact hh.resolve_right (by linarith [norm_nonneg (half x)])

def valid (n : Nat) := n ∈ [1,2,8,9,45]

theorem gate_units (n : Nat) (h : valid n) :
    ‖half (gate n).1‖ = 1 ∧ ‖half (gate n).2‖ = 1 := by
  simp [valid] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> apply half_unit <;> decide

def gateIso (n : Nat) (h : valid n) : ℍ →ₗᵢ[ℝ] ℍ where
  toFun := act n
  map_add' := by intros; simp [act, mul_add, add_mul]
  map_smul' := by intros; simp [act]
  norm_map' := by
    intro u
    obtain ⟨hl,hr⟩ := gate_units n h
    change ‖act n u‖ = ‖u‖
    simp [act, norm_mul, hl, hr]

theorem exact_isometry (n : Nat) (hn : valid n) (x : Q) (h : exactStep n x = true) :
    half (step n x) = gateIso n hn (half x) := step_real n x h

def point (f : Frame) (t u v : ℝ) : ℍ :=
  half f.a + t • half f.b + u • half f.c + v • half f.d

def evalForm (t u v : ℝ) (p : List Int) : ℝ :=
  ((p[0]! : ℝ) + p[1]!*t + p[2]!*u + p[3]!*v + p[4]!*t^2 +
    p[5]!*u^2 + p[6]!*v^2 + p[7]!*t*u + p[8]!*t*v + p[9]!*u*v)/4

theorem form_real (f g : Frame) (t u v : ℝ) :
    ⟪point f t u v, point g t u v⟫ = evalForm t u v (form f g) := by
  simp only [point, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_half]
  simp [evalForm,form,cross]
  ring

def nextFrame (n : Nat) (f : Frame) : Frame :=
  ⟨step n f.a, step n f.b, step n f.c, step n f.d⟩

theorem next_point (n : Nat) (f : Frame) (t u v : ℝ) (hn : valid n)
    (h : [f.a,f.b,f.c,f.d].all (exactStep n) = true) :
    point (nextFrame n f) t u v = act n (point f t u v) := by
  simp at h
  change _ = gateIso n hn (point f t u v)
  simp only [point, nextFrame, map_add, map_smul, exact_isometry n hn _ h.1,
    exact_isometry n hn _ h.2.1, exact_isometry n hn _ h.2.2.1, exact_isometry n hn _ h.2.2.2]

def readings (x : ℍ) : List Nat → List ℝ
  | [] => []
  | n::ns => ⟪x,act n x⟫ :: readings (act n x) ns

theorem readings_walk (w : List Nat) (f : Frame) (t u v : ℝ)
    (ok : ∀ n ∈ w, valid n) (full : (walk f w).length = w.length) :
    readings (point f t u v) w = (walk f w).map (evalForm t u v) := by
  induction w generalizing f with
  | nil => rfl
  | cons n ns ih =>
    rw [walk] at full ⊢
    split at full
    · rename_i h
      rw [ite_eq_left h, readings, ← next_point n f t u v (ok n (by simp)) h,
        form_real, List.map_cons]
      simp only [List.length_cons, Nat.succ.injEq] at full
      exact congrArg (List.cons _) (ih _ (fun i hi => ok i (List.mem_cons_of_mem _ hi)) full)
    · simp at full

theorem three_readings (w : List Nat) (hw : w ∈ [w0,w1,w2]) (t u v : ℝ) :
    readings (point start t u v) w = (walk start w).map (evalForm t u v) := by
  apply readings_walk
  · simp at hw
    rcases hw with rfl | rfl | rfl <;> simp [w0,w1,w2,valid]
  · simp at hw
    rcases hw with rfl | rfl | rfl <;> decide +kernel

theorem common_inner (w : List Nat) (hw : w ∈ [w0,w1,w2]) (f : List Int → ℝ) :
    ((inner w).map f).sum = f plus + f minus := by
  simp at hw
  rcases hw with rfl | rfl | rfl
  · have h := congrArg (fun p => p.2.1) first_word
    change inner w0 = [plus,minus] at h
    simp [h]
  · have h := congrArg (fun p => p.2.1) second_word
    change inner w1 = [plus,minus] at h
    simp [h]
  · have h := congrArg (fun p => p.2.1) third_word
    change inner w2 = [minus,plus] at h
    simp [h,add_comm]

#print axioms common_inner
#print axioms three_readings
#print axioms readings_walk
#print axioms form_real
#print axioms next_point
#print axioms exact_isometry
#print axioms gate_units
#print axioms half_unit
#print axioms lift_mul
#print axioms inner_half
#print axioms step_real
end
end NativeWords
