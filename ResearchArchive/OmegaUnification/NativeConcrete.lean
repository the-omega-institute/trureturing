import NativeArcMean
import NativePathTotals

namespace NativeWords
open NativeFourAxis Real
open scoped Quaternion RealInnerProductSpace
noncomputable section

def vec (t u v : ℝ) : ℍ := ⟨0,t,u,v⟩

theorem start_vec (t u v : ℝ) : point start t u v = 1 + vec t u v := by
  ext <;> norm_num [point,start,half,lift,vec]

def realized (p : List Int) : Prop :=
  ∃ F T : ℍ →ₗᵢ[ℝ] ℍ, ∀ t u v : ℝ, evalForm t u v p =
    ⟪F (1+vec t u v), T (F (1+vec t u v))⟫

theorem walk_realized (w : List Nat) (f : Frame) (F : ℍ →ₗᵢ[ℝ] ℍ)
    (hf : ∀ t u v, point f t u v = F (1+vec t u v))
    (ok : ∀ n ∈ w, valid n) (p : List Int) (h : p ∈ walk f w) : realized p := by
  induction w generalizing f F with
  | nil => simp [walk] at h
  | cons n ns ih =>
    rw [walk] at h
    split at h
    · rename_i he
      have hn := ok n (by simp)
      have hg (t u v) : point (nextFrame n f) t u v =
          (gateIso n hn).comp F (1+vec t u v) := by
        rw [next_point n f t u v hn he,hf]
        rfl
      rcases List.mem_cons.mp h with eq | tail
      · subst p
        refine ⟨F,gateIso n hn,fun t u v => ?_⟩
        change evalForm t u v (form f (nextFrame n f)) = _
        rw [← form_real,hg,hf]
        rfl
      · exact ih _ _ hg (fun i hi => ok i (List.mem_cons_of_mem _ hi)) tail
    · simp at h

theorem vec_sq (t u v : ℝ) : ‖vec t u v‖^2 = t^2+u^2+v^2 := by
  rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
  simp [vec]
  ring

theorem edge_coeff (p : List Int) (F T : ℍ →ₗᵢ[ℝ] ℍ)
    (hr : ∀ t u v : ℝ, evalForm t u v p = ⟪F (1+vec t u v), T (F (1+vec t u v))⟫)
    (u v : ℝ) :
    edgeLinear T (F 1) (F (vec 0 u v)) = lin u v p := by
  have ha := hr 0 u v
  have hb := hr 0 (-u) (-v)
  have hn : vec 0 (-u) (-v) = -vec 0 u v := by ext <;> simp [vec]
  rw [hn] at hb
  simp only [evalForm,map_add,map_neg,inner_add_left,inner_add_right,
    inner_neg_left,inner_neg_right] at ha hb
  unfold edgeLinear lin
  linarith only [ha,hb]

theorem edge_origin (p : List Int) (F T : ℍ →ₗᵢ[ℝ] ℍ)
    (hr : ∀ t u v : ℝ, evalForm t u v p = ⟪F (1+vec t u v), T (F (1+vec t u v))⟫)
    (hp : p.head? = some 2) : ⟪F 1,T (F 1)⟫ = 1/2 := by
  have h := hr 0 0 0
  have hz : vec 0 0 0 = 0 := by ext <;> simp [vec]
  have h2 : p[0]! = 2 := by cases p <;> simp_all
  rw [hz,add_zero] at h
  rw [← h]
  norm_num [evalForm,h2]

theorem edge_arc (p : List Int) (F T : ℍ →ₗᵢ[ℝ] ℍ)
    (hr : ∀ t u v : ℝ, evalForm t u v p = ⟪F (1+vec t u v), T (F (1+vec t u v))⟫)
    (t u v : ℝ) : arccos (overlap T (F 1) (F (vec t u v))) = arc t u v p := by
  rw [arc,overlap,hr,← F.map_add,F.norm_map,vec_sq]
  simp only [add_assoc]

theorem vec_sub (t y z r s : ℝ) :
    vec t y z - vec t r s = vec 0 (y-r) (z-s) := by
  ext <;> simp [vec]

theorem vec_orth (F : ℍ →ₗᵢ[ℝ] ℍ) (t y z : ℝ) :
    ⟪F (vec t y z), F 1⟫ = 0 := by
  rw [F.inner_map_map,Quaternion.inner_def]
  simp [vec]

theorem outer_bound (w : List Nat) (hw : w ∈ [w0,w1,w2])
    (p : List Int) (hp : p ∈ outer w) (t y z r s : ℝ)
    (hx : ‖vec t y z‖ ≤ 1/1024) (hy : ‖vec t r s‖ = ‖vec t y z‖) :
    |1024*(arc t y z p-arc t r s p-
      lin ((-(2/√3))*(y-r)) ((-(2/√3))*(z-s)) p)| ≤ 10*‖vec 0 (y-r) (z-s)‖ := by
  have ok : ∀ n ∈ w, valid n := by
    simp at hw
    rcases hw with rfl | rfl | rfl <;> simp [w0,w1,w2,valid]
  obtain ⟨hm,hh⟩ := List.mem_filter.mp hp
  obtain ⟨F,T,hr⟩ := walk_realized w start (LinearIsometry.id) start_vec ok p hm
  have he : ‖F 1‖ = 1 := by simp
  have h0 := edge_origin p F T hr (by simpa using hh)
  have h := isometry_arc T (F 1) (F (vec t y z)) (F (vec t r s)) he h0
    (vec_orth F t y z) (vec_orth F t r s) (by simpa using hx) (by simpa using hy)
  rw [edge_arc p F T hr,edge_arc p F T hr,← F.map_sub,vec_sub,F.norm_map] at h
  have hc := edge_coeff p F T hr (y-r) (z-s)
  unfold edgeLinear at hc
  rw [hc] at h
  have hl (c : ℝ) : lin (c*(y-r)) (c*(z-s)) p = c*lin (y-r) (z-s) p := by
    unfold lin
    ring
  rw [hl]
  exact h

theorem normalized_joint (t y z r s δ k : ℝ)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hc : y^2+z^2 = r^2+s^2) (hx : ‖vec t y z‖ ≤ 1/1024)
    (ha : compatible (triple t y z) (triple t r s) δ) :
    let a := 1 / √(1+t^2+y^2+z^2)
    compatible (volumes (a*t) (a*y) (a*z))
      (fun i => -volumes (a*t) (a*r) (a*s) i) ((a*t)^3+k^3) →
    25*((a*y)^2+(a*z)^2) ≤ 18*δ^2+50*k^2 := by
  intro a hv
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1 := by
    have h : 1 ≤ √(1+t^2+y^2+z^2) := by
      rw [Real.one_le_sqrt]
      nlinarith [sq_nonneg t,sq_nonneg y,sq_nonneg z]
    exact div_le_self (by norm_num) h
  have hy : ‖vec t r s‖ = ‖vec t y z‖ := by
    have eq : ‖vec t r s‖^2 = ‖vec t y z‖^2 := by rw [vec_sq,vec_sq]; linarith
    nlinarith [norm_nonneg (vec t y z), norm_nonneg (vec t r s)]
  refine concrete_joint t y z r s (a*t) (a*y) (a*z) (a*r) (a*s) δ k
    ‖vec 0 (y-r) (z-s)‖ (-(2/√3)) hd (by positivity) ?_ ?_ ?_ ?_ ?_ ha hv
  · simp only [mul_pow, ← mul_add, hc]
  · have h := mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith)
      (show 0 ≤ (y-r)^2+(z-s)^2 by positivity)
    linarith only [h]
  · rw [neg_sq, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  · rw [vec_sq]
    ring
  · exact fun w hw p hp => outer_bound w hw p hp t y z r s hx hy

theorem volume_cover (x y z k : ℝ) (hx : 0 ≤ x)
    (h : |y|^3+|z|^3 ≤ k^3) :
    compatible (volumes x y z) (fun i => -volumes x y z i) (x^3+k^3) := by
  have hy := abs_le.mp (le_of_eq (abs_pow y 3))
  have hz := abs_le.mp (le_of_eq (abs_pow z 3))
  have hp : 0 ≤ x^3 := by positivity
  refine ⟨3*x*y*z,-(3*x*y*z),fun _ => 0,fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp only [volumes, cubic] <;> constructor <;> constructor <;> linarith

def scaleFactor (t y z : ℝ) := 1 / √(1+t^2+y^2+z^2)

def ambiguity (t y z k : ℝ) : Prop :=
  let a := scaleFactor t y z
  ∃ r s : ℝ, y^2+z^2 = r^2+s^2 ∧ compatible (triple t y z) (triple t r s) 0 ∧
    compatible (volumes (a*t) (a*y) (a*z))
      (fun i => -volumes (a*t) (a*r) (a*s) i) ((a*t)^3+k^3)

def radiusSq (t y z : ℝ) :=
  (scaleFactor t y z*y)^2 + (scaleFactor t y z*z)^2

theorem sufficient_budget (t y z k : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (h : radiusSq t y z ≤ k^2) : ambiguity t y z k := by
  let a := scaleFactor t y z
  have ha : 0 ≤ a := by unfold a scaleFactor; positivity
  change (a*y)^2+(a*z)^2 ≤ k^2 at h
  refine ⟨y,z,rfl,?_,volume_cover _ _ _ _ (mul_nonneg ha ht) ?_⟩
  · exact ⟨0,0,triple t y z,by intro i; simp⟩
  · have hy : |a*y| ≤ k := by nlinarith [sq_abs (a*y),sq_nonneg (a*z)]
    have hz : |a*z| ≤ k := by nlinarith [sq_abs (a*z),sq_nonneg (a*y)]
    nlinarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg (a*y)),
      mul_le_mul_of_nonneg_right hz (sq_nonneg (a*z)), mul_le_mul_of_nonneg_right h hk,
      congrArg (fun b => |a*y| * b) (sq_abs (a*y)),
      congrArg (fun b => |a*z| * b) (sq_abs (a*z))]

theorem necessary_budget (t y z k : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hx : ‖vec t y z‖ ≤ 1/1024) (h : ambiguity t y z k) :
    radiusSq t y z ≤ 2*k^2 := by
  obtain ⟨r,s,hc,ha,hv⟩ := h
  have hh := normalized_joint t y z r s 0 k le_rfl ht hk hc hx ha hv
  unfold radiusSq scaleFactor
  linarith

open Filter

theorem budget_rate (t y z B : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hx : ∀ᶠ n in atTop, ‖vec (t n) (y n) (z n)‖ ≤ 1/1024) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, radiusSq (t n) (y n) (z n) ≤ (C*B n)^2) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ambiguity (t n) (y n) (z n) (C*B n)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [ht,hb,h] with n tn bn hn
    exact sufficient_budget _ _ _ _ tn (mul_nonneg hC bn) hn
  · rintro ⟨C,hC,h⟩
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [ht,hb,hx,h] with n tn bn xn hn
    have hu := necessary_budget _ _ _ _ tn (mul_nonneg hC bn) xn hn
    nlinarith only [hu,sq_nonneg (C*B n)]

#print axioms budget_rate
#print axioms sufficient_budget
#print axioms necessary_budget
#print axioms volume_cover
#print axioms normalized_joint
#print axioms start_vec
#print axioms vec_sq
#print axioms edge_coeff
#print axioms edge_origin
#print axioms edge_arc
#print axioms vec_sub
#print axioms vec_orth
#print axioms outer_bound
#print axioms walk_realized
end
end NativeWords
