/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Analytic
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Analytic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Analytic endpoint bounds and the exact cyclic and monotone matrix reductions for mixed Tribonacci edge words. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace TribonacciEdgeRunBounds

private theorem root_lt (t : ℝ) (ht : 1 < t) (hc : t^3 = t^2 + t + 1) :
    t < 37 / 20 := by
  by_contra! H
  have p₁ : 0 ≤ (t - 37/20) * (t^2 - t + (37/20 : ℝ)^2 - 37/20 + t*(37/20)-1) := by
    refine mul_nonneg (sub_nonneg.mpr H) ?_
    have a : 0 ≤ t * (t-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith [hc]

-- Perron value of the limiting run pair, `c²`, is below the target.
private theorem saturated_pair_lt (t : ℝ) (h₁ : 1 < t) (h₂ : t < 2)
    (hc : t^3 = t^2 + t + 1) : (1 / (t - 1)) ^ 2 < t := by
  have hn : 0 < (t - 1)^2 := sq_pos_of_pos (sub_pos.mpr h₁)
  have he : 1 < t * (t - 1)^2 := by
    nlinarith [hc, mul_pos (show 0 < t by linarith) (sub_pos.mpr h₂)]
  calc
    (1 / (t - 1))^2 = 1 / (t - 1)^2 := by rw [div_pow, one_pow]
    _ < t := (div_lt_iff₀ hn).mpr he

-- A fixed vector (21/20,1) gives a rational weighted-row lower bound.
private theorem six_pair_weighted_margin (t : ℝ) (h₁ : 1 < t)
    (hc : t^3 = t^2 + t + 1) :
    t < (41/37 : ℝ)^6 ∧
      (41/37 : ℝ) * (21/20) ≤ ((1/t) + (1/t)^2) * (21/20) + (1/t)^2 ∧
      (41/37 : ℝ) ≤ (1/t) * (21/20) + (1/t) := by
  have hp : 0 < t := by linarith
  have htop := root_lt t h₁ hc
  have hi : (20 : ℝ)/37 ≤ 1/t := by
    apply (le_div_iff₀ hp).mpr
    linarith
  have hi0 : 0 ≤ 1/t - 20/37 := sub_nonneg.mpr hi
  have hs : (20/37 : ℝ)^2 ≤ (1/t)^2 := by
    have hsum : 0 ≤ 1/t + 20/37 := by linarith
    nlinarith [mul_nonneg hi0 hsum]
  refine ⟨htop.trans (by norm_num), ?_, ?_⟩
  · linarith
  · linarith

structure CubicCoeff where
  a : ℤ
  b : ℤ
  c : ℤ

def CubicCoeff.eval (p : CubicCoeff) (x : ℝ) : ℝ :=
  p.a + p.b * x + p.c * x^2

def CubicCoeff.mul (p q : CubicCoeff) : CubicCoeff :=
  let u := p.b*q.c + p.c*q.b
  let v := p.c*q.c
  ⟨p.a*q.a+u-v, p.a*q.b+p.b*q.a-u+2*v, p.a*q.c+p.b*q.b+p.c*q.a-u⟩

private theorem eval_reduced_mul (x : ℝ) (h : x^3 = 1-x-x^2) (p q : CubicCoeff) :
    (p.mul q).eval x = p.eval x * q.eval x := by
  have h₄ : x^4 = -1 + 2*x := by
    calc
      x^4 = x * x^3 := by ring
      _ = x * (1-x-x^2) := by rw [h]
      _ = x - x^2 - x^3 := by ring
      _ = -1 + 2*x := by rw [h]; ring
  have e : p.eval x * q.eval x =
      (p.a : ℝ)*q.a + (p.a*q.b+p.b*q.a : ℝ)*x +
      (p.a*q.c+p.b*q.b+p.c*q.a : ℝ)*x^2 +
      (p.b*q.c+p.c*q.b : ℝ)*x^3 + (p.c : ℝ)*q.c*x^4 := by
    unfold CubicCoeff.eval
    ring
  rw [e, h, h₄]
  unfold CubicCoeff.eval CubicCoeff.mul
  push_cast
  ring

noncomputable def positiveRoot (a b c d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a-d)^2 + 4*b*c)) / 2

private theorem root_left_witness (a b c d : ℝ) (hb : 0 < b) (hc : 0 < c) :
    let r := positiveRoot a b c d
    0 < r-a ∧ c*b + (r-a)*d = r*(r-a) := by
  let Q : ℝ := (a-d)^2 + 4*b*c
  let q : ℝ := Real.sqrt Q
  have hbc := mul_pos hb hc
  have hQ : 0 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg (a-d)]
  have hs : q*q = Q := by
    dsimp [q]
    simpa [pow_two] using Real.sq_sqrt hQ
  have hn : 0 ≤ q := Real.sqrt_nonneg _
  have hlt : a-d < q := by
    by_contra! H
    have hmul := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ a-d+q by linarith)
    dsimp [Q] at hs
    nlinarith
  change 0 < (a+d+q)/2-a ∧ _
  refine ⟨?_, ?_⟩
  · linarith
  · change c*b + ((a+d+q)/2-a)*d = ((a+d+q)/2)*((a+d+q)/2-a)
    dsimp [Q] at hs
    nlinarith

private theorem root_compare (a b c d x y k : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) :
    let r := positiveRoot a b c d
    ((k*x ≤ a*x+b*y ∧ k*y ≤ c*x+d*y) → k ≤ r) ∧
    ((a*x+b*y ≤ k*x ∧ c*x+d*y ≤ k*y) → r ≤ k) ∧
    ((k*x ≤ a*x+b*y ∧ k*y ≤ c*x+d*y) ∧
      (k*x < a*x+b*y ∨ k*y < c*x+d*y) → k < r) := by
  dsimp only
  let r := positiveRoot a b c d
  obtain ⟨hpos, he⟩ := root_left_witness a b c d hb hc
  change 0 < r-a at hpos
  change c*b + (r-a)*d = r*(r-a) at he
  have t : c*(a*x+b*y) + (r-a)*(c*x+d*y) = r*(c*x+(r-a)*y) := by
    calc
      _ = (c*a+(r-a)*c)*x + (c*b+(r-a)*d)*y := by ring
      _ = _ := by rw [he]; ring
  have w : 0 < c*x+(r-a)*y := add_pos (mul_pos hc hx) (mul_pos hpos hy)
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨u,v⟩
    change k ≤ r
    apply le_of_mul_le_mul_right _ w
    nlinarith [mul_le_mul_of_nonneg_left u hc.le, mul_le_mul_of_nonneg_left v hpos.le]
  · intro ⟨u,v⟩
    change r ≤ k
    apply le_of_mul_le_mul_right _ w
    nlinarith [mul_le_mul_of_nonneg_left u hc.le, mul_le_mul_of_nonneg_left v hpos.le]
  · intro ⟨⟨u,v⟩, w'⟩
    change k < r
    apply lt_of_mul_lt_mul_right _ w.le
    rcases w' with e | e
    · nlinarith [mul_lt_mul_of_pos_left e hc, mul_le_mul_of_nonneg_left v hpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left u hc.le, mul_lt_mul_of_pos_left e hpos]


end TribonacciEdgeRunBounds

set_option autoImplicit false
namespace TribonacciEdgeCone

def inCone (C : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1 ≤ C*z.2 ∧ z.2 ≤ C*z.1
def inInterior (C : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1 < C*z.2 ∧ z.2 < C*z.1
def nondecreasing (z w : ℝ × ℝ) : Prop := z.1 ≤ w.1 ∧ z.2 ≤ w.2
def strictSome (z w : ℝ × ℝ) : Prop :=
  nondecreasing z w ∧ (z.1 < w.1 ∨ z.2 < w.2)

def runA (C u : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (u*z.1+C*(1-u)*z.2,z.2)
def runB (C u : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1,u*z.2+C*(1-u)*z.1)

private theorem runA_cone (C u : ℝ) (hC : 1 < C) (hu : 0 < u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) :
    inCone C (runA C u z) ∧ (runA C u z).2 < C*(runA C u z).1 ∧
      (z.1 < C*z.2 → inInterior C (runA C u z)) := by
  rcases hz with ⟨hx,hy,hxy,hyx⟩
  dsimp [runA, inCone, inInterior]
  have hC' : 0 < C := by linarith
  have hnew : 0 < u*z.1+C*(1-u)*z.2 :=
    add_pos (mul_pos hu hx) (mul_pos (mul_pos hC' (by linarith)) hy)
  have hued := mul_le_mul_of_nonneg_left hxy hu.le
  have hyu := mul_le_mul_of_nonneg_left hyx hu.le
  have hC2 : 1 < C*C := by nlinarith [sq_nonneg (C-1)]
  have hpos := mul_pos (mul_pos (sub_pos.mpr hC2) (sub_pos.mpr hu')) hy
  have strictLower : z.2 < C*(u*z.1+C*(1-u)*z.2) := by nlinarith
  refine ⟨⟨hnew,hy,?_,strictLower.le⟩,strictLower,?_⟩
  · nlinarith
  · intro hs
    exact ⟨hnew,hy,by nlinarith [mul_lt_mul_of_pos_left hs hu],strictLower⟩

private theorem runB_cone (C u : ℝ) (hC : 1 < C) (hu : 0 < u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) :
    inCone C (runB C u z) ∧ (runB C u z).1 < C*(runB C u z).2 ∧
      (z.2 < C*z.1 → inInterior C (runB C u z)) := by
  rcases hz with ⟨hx,hy,hxy,hyx⟩
  obtain ⟨⟨hp,hq,hu1,hu2⟩,hs,hi⟩ :=
    runA_cone C u hC hu hu' (z.2,z.1) ⟨hy,hx,hyx,hxy⟩
  refine ⟨⟨hq,hp,hu2,hu1⟩,hs,?_⟩
  intro ht
  obtain ⟨ha,hb,hc,hd⟩ := hi ht
  exact ⟨hb,ha,hd,hc⟩

private theorem reversed_run_parameters (C u v : ℝ) (h : v < u) (z : ℝ × ℝ)
    (hz : inInterior C z) :
    strictSome (runA C u z) (runA C v z) ∧
      strictSome (runB C u z) (runB C v z) := by
  rcases hz with ⟨_,_,hx,hy⟩
  have ha := mul_pos (sub_pos.mpr h) (sub_pos.mpr hx)
  have hb := mul_pos (sub_pos.mpr h) (sub_pos.mpr hy)
  have ha' : (runA C u z).1 < (runA C v z).1 := by dsimp [runA]; nlinarith
  have hb' : (runB C u z).2 < (runB C v z).2 := by dsimp [runB]; nlinarith
  exact ⟨⟨⟨ha'.le,le_rfl⟩,Or.inl ha'⟩,⟨⟨le_rfl,hb'.le⟩,Or.inr hb'⟩⟩

private theorem runA_preserves_strict_order (C u : ℝ) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1) (z w : ℝ × ℝ) (h : strictSome z w) :
    strictSome (runA C u z) (runA C u w) := by
  rcases h with ⟨⟨h1,h2⟩,hs⟩
  have hn : 0 ≤ C*(1-u) := mul_nonneg hC.le (by linarith)
  have ha := mul_le_mul_of_nonneg_left h2 hn
  have hb := mul_le_mul_of_nonneg_left h1 hu.le
  refine ⟨⟨?_,h2⟩,?_⟩
  · dsimp [runA]; linarith
  · rcases hs with he|he
    · left
      dsimp [runA]; linarith [mul_lt_mul_of_pos_left he hu]
    · exact Or.inr he

private theorem runB_preserves_strict_order (C u : ℝ) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1) (z w : ℝ × ℝ) (h : strictSome z w) :
    strictSome (runB C u z) (runB C u w) := by
  rcases h with ⟨⟨h1,h2⟩,hs⟩
  obtain ⟨⟨ha,hb⟩,hc⟩ :=
    runA_preserves_strict_order C u hC hu hu' (z.2,z.1) (w.2,w.1)
      ⟨⟨h2,h1⟩,hs.symm⟩
  exact ⟨⟨hb,ha⟩,hc.symm⟩

private theorem alternating_pair_interior (C u v : ℝ) (hC : 1 < C)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (z : ℝ × ℝ) (hz : inCone C z) :
    inInterior C (runA C u (runB C v z)) ∧ inInterior C (runB C v (runA C u z)) := by
  obtain ⟨hb,hbs,_⟩ := runB_cone C v hC hv hv' z hz
  obtain ⟨ha,has,_⟩ := runA_cone C u hC hu hu' z hz
  exact ⟨(runA_cone C u hC hu hu' _ hb).2.2 hbs,
    (runB_cone C v hC hv hv' _ ha).2.2 has⟩

-- Explicit matrix of A(u)B(v); the all-ones positive witness proves
-- its larger root is at most the saturation ceiling C².
private theorem alternating_pair_root_le (C u v : ℝ) (hC : 1 < C)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    TribonacciEdgeRunBounds.positiveRoot
      (u+C^2*(1-u)*(1-v)) (C*(1-u)*v) (C*(1-v)) v ≤ C^2 := by
  have hC0 : 0 < C := by linarith
  have H : inCone C (1,1) := ⟨zero_lt_one,zero_lt_one,by simpa using hC.le,by simpa using hC.le⟩
  have H' := (runB_cone C v hC hv hv' (1,1) H).1
  have HB : (runB C v (1,1)).2 ≤ C := by
    have h := H'.2.2.2
    simpa [runB] using h
  have HA : (runA C u (runB C v (1,1))).1 ≤ C^2 := by
    have h := (runA_cone C u hC hu hu' _ H').1.2.2.1
    exact h.trans (by simpa [pow_two,runA] using (mul_le_mul_of_nonneg_left HB hC0.le))
  have HB2 : (runA C u (runB C v (1,1))).2 ≤ C^2 := by
    change (runB C v (1,1)).2 ≤ C^2
    exact HB.trans (by nlinarith [sq_nonneg (C-1)])
  have h1 : (u+C^2*(1-u)*(1-v))*1 + (C*(1-u)*v)*1 ≤ C^2*1 := by
    dsimp [runA,runB] at HA
    nlinarith
  have h2 : (C*(1-v))*1 + v*1 ≤ C^2*1 := by
    dsimp [runA,runB] at HB2
    linarith
  exact (TribonacciEdgeRunBounds.root_compare _ _ _ _ 1 1 _
    (mul_pos (mul_pos hC0 (sub_pos.mpr hu')) hv)
    (mul_pos hC0 (sub_pos.mpr hv')) zero_lt_one zero_lt_one).2.1 ⟨h1,h2⟩

private theorem two_runs_cannot_reach_target (t u v : ℝ) (h₁ : 1 < t) (h₂ : t < 2)
    (hc : t^3 = t^2+t+1) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C : ℝ := 1/(t-1)
    TribonacciEdgeRunBounds.positiveRoot
      (u+C^2*(1-u)*(1-v)) (C*(1-u)*v) (C*(1-v)) v < t := by
  let C : ℝ := 1/(t-1)
  have hC : 1 < C := by
    exact (lt_div_iff₀ (sub_pos.mpr h₁)).mpr (by linarith)
  exact (alternating_pair_root_le C u v hC hu hu' hv hv').trans_lt
    (TribonacciEdgeRunBounds.saturated_pair_lt t h₁ h₂ hc)

private theorem target_trace_forces_root (a b c d t : ℝ) (ht : 0 < t)
    (hd : a*d-b*c < t^2) (hs : a+d = t+(a*d-b*c)/t) :
    TribonacciEdgeRunBounds.positiveRoot a b c d = t := by
  let det : ℝ := a*d-b*c
  have hf : det/t < t := (div_lt_iff₀ ht).mpr (by simpa [det,pow_two] using hd)
  have hh : t*(det/t) = det := by field_simp
  have hdsc : (a-d)^2 + 4*b*c = (t-det/t)^2 := by
    calc
      _ = (a+d)^2 - 4*det := by dsimp [det]; ring
      _ = (t-det/t)^2 := by rw [hs]; nlinarith
  unfold TribonacciEdgeRunBounds.positiveRoot
  rw [hdsc, Real.sqrt_sq (sub_nonneg.mpr hf.le), hs]
  ring

-- Actual normalized trace obstruction for two positive run parameters.
-- This excludes equality, not merely an approximate numerical crossing.
private theorem two_run_trace_exclusion (t u v : ℝ) (h₁ : 1 < t) (h₂ : t < 2)
    (hc : t^3 = t^2+t+1) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C : ℝ := 1/(t-1)
    u + C^2*(1-u)*(1-v) + v ≠ t + u*v/t := by
  let C : ℝ := 1/(t-1)
  let a : ℝ := u+C^2*(1-u)*(1-v)
  let b : ℝ := C*(1-u)*v
  let c : ℝ := C*(1-v)
  have hdet : a*v-b*c = u*v := by dsimp [a,b,c]; ring
  have hdet' : a*v-b*c < t^2 := by
    rw [hdet]
    nlinarith [mul_lt_mul_of_pos_right hu' hv, sq_nonneg (t-1)]
  change a+v ≠ t+u*v/t
  intro he
  have rhs : a+v = t+(a*v-b*c)/t := by rw [hdet]; exact he
  have hr := target_trace_forces_root a b c v t (by linarith) hdet' rhs
  have hl := two_runs_cannot_reach_target t u v h₁ h₂ hc hu hu' hv hv'
  exact hl.ne (show TribonacciEdgeRunBounds.positiveRoot a b c v = t from hr)


end TribonacciEdgeCone

set_option autoImplicit false
namespace TribonacciEdgeMany
open TribonacciEdgeCone

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mat.app (m : Mat) (v : ℝ × ℝ) : ℝ × ℝ :=
  (m.a*v.1+m.b*v.2,m.c*v.1+m.d*v.2)
def Mat.mul (m n : Mat) : Mat :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.d,m.c*n.a+m.d*n.c,m.c*n.b+m.d*n.d⟩
def Mat.pos (m : Mat) : Prop := 0 < m.a ∧ 0 < m.b ∧ 0 < m.c ∧ 0 < m.d
def Mat.nonneg (m : Mat) : Prop := 0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c ∧ 0 ≤ m.d

def scale (k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (k*v.1,k*v.2)
def Mat.one : Mat := ⟨1,0,0,1⟩
def pairs : List Mat → Mat
  | [] => Mat.one
  | m :: ms => m.mul (pairs ms)

private theorem mul_app (m n : Mat) (v : ℝ × ℝ) :
    (m.mul n).app v = m.app (n.app v) := by ext <;> simp [Mat.mul,Mat.app] <;> ring
private theorem app_scale (m : Mat) (v : ℝ × ℝ) (k : ℝ) :
    m.app (scale k v) = scale k (m.app v) := by ext <;> simp [Mat.app,scale] <;> ring

theorem ordered (m : Mat) (hm : m.nonneg) (v w : ℝ × ℝ) (h : nondecreasing v w) :
    nondecreasing (m.app v) (m.app w) := by
  rcases hm with ⟨ha,hb,hc,hd⟩
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 ha) (mul_le_mul_of_nonneg_left h.2 hb),
    add_le_add (mul_le_mul_of_nonneg_left h.1 hc) (mul_le_mul_of_nonneg_left h.2 hd)⟩

private theorem boost (ms : List Mat) (v : ℝ × ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ m ∈ ms, m.nonneg ∧ nondecreasing (scale k v) (m.app v)) :
    nondecreasing (scale (k^ms.length) v) ((pairs ms).app v) := by
  induction ms with
  | nil => simp [pairs,Mat.one,Mat.app,scale,nondecreasing]
  | cons m ms ih =>
    obtain ⟨hm,he⟩ := h m (by simp)
    have ht := ih (fun n hn => h n (by simp [hn]))
    have ho := ordered m hm _ _ ht
    rw [app_scale] at ho
    have hp : 0 ≤ k^ms.length := pow_nonneg hk _
    have he' : nondecreasing (scale (k^ms.length) (scale k v))
        (scale (k^ms.length) (m.app v)) := by
      exact ⟨mul_le_mul_of_nonneg_left he.1 hp,mul_le_mul_of_nonneg_left he.2 hp⟩
    change nondecreasing (scale (k^(ms.length+1)) v) ((m.mul (pairs ms)).app v)
    rw [mul_app]
    have hsc : scale (k^(ms.length+1)) v = scale (k^ms.length) (scale k v) := by
      ext <;> simp [scale,pow_succ] <;> ring
    rw [hsc]
    exact ⟨he'.1.trans ho.1,he'.2.trans ho.2⟩

private theorem pair_root_lower (ms : List Mat) (v : ℝ × ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hx : 0 < v.1) (hy : 0 < v.2)
    (hb : 0 < (pairs ms).b) (hc : 0 < (pairs ms).c)
    (h : ∀ m ∈ ms, m.nonneg ∧ nondecreasing (scale k v) (m.app v)) :
    k^ms.length ≤ TribonacciEdgeRunBounds.positiveRoot
      (pairs ms).a (pairs ms).b (pairs ms).c (pairs ms).d := by
  have he := boost ms v k hk h
  exact (TribonacciEdgeRunBounds.root_compare _ _ _ _ v.1 v.2 _ hb hc hx hy).1 he

def pair (C u v : ℝ) : Mat :=
  ⟨u+C^2*(1-u)*(1-v),C*(1-u)*v,C*(1-v),v⟩

private theorem pair_pos (C u v : ℝ) (hC : 0 < C)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    (pair C u v).pos := by
  have ht := mul_pos (mul_pos (sq_pos_of_pos hC) (sub_pos.mpr hu')) (sub_pos.mpr hv')
  exact ⟨add_pos hu ht,mul_pos (mul_pos hC (sub_pos.mpr hu')) hv,
    mul_pos hC (sub_pos.mpr hv'),hv⟩

private theorem list_pos (ms : List Mat) (hne : ms ≠ []) (h : ∀ m ∈ ms, m.pos) : (pairs ms).pos := by
  induction ms with
  | nil => exact (hne rfl).elim
  | cons m ms ih =>
    have hm := h m (by simp)
    by_cases hs : ms = []
    · subst ms
      rcases hm with ⟨ha,hb,hc,hd⟩
      simpa [pairs,Mat.one,Mat.mul,Mat.pos] using And.intro ha (And.intro hb (And.intro hc hd))
    · obtain ⟨ha,hb,hc,hd⟩ := hm
      obtain ⟨hA,hB,hC,hD⟩ := ih hs (fun n hn => h n (by simp [hn]))
      exact ⟨add_pos (mul_pos ha hA) (mul_pos hb hC),
        add_pos (mul_pos ha hB) (mul_pos hb hD),
        add_pos (mul_pos hc hA) (mul_pos hd hC),
        add_pos (mul_pos hc hB) (mul_pos hd hD)⟩

private theorem one_pair_uniform_boost (t u v : ℝ) (h₁ : 1 < t)
    (hc : t^3=t^2+t+1) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 1/t) (hv' : v ≤ 1/t) :
    let C : ℝ := 1/(t-1)
    let z : ℝ × ℝ := (21/20,1)
    (pair C u v).pos ∧ nondecreasing (scale (41/37) z) ((pair C u v).app z) := by
  let C : ℝ := 1/(t-1)
  let l : ℝ := 1/t
  let x : ℝ := 21/20
  have ht : 0 < t := by linarith
  have htop := TribonacciEdgeRunBounds.root_lt t h₁ hc
  have hC : x < C := (lt_div_iff₀ (sub_pos.mpr h₁)).mpr (by dsimp [x]; linarith)
  have hl : 0 < l := div_pos zero_lt_one ht
  have hl' : l < 1 := (div_lt_iff₀ ht).mpr (by simpa using h₁)
  have hC1 : 1 < C := (show 1 < x by norm_num [x]).trans hC
  have hC0 : 0 < C := by linarith
  have hx : 0 < x := by norm_num [x]
  have hcx : 1 ≤ C*x := by nlinarith [mul_nonneg (show 0 ≤ x-1 by norm_num [x]) hC0.le]
  have he : C*(1-l) = l := by
    dsimp [C,l]
    field_simp
  let s := l+C*(1-l)*x
  let w := v+C*(1-v)*x
  have hws : s ≤ w := by
    dsimp [s,w]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hcx)]
  have hcone : inCone C (x,1) := ⟨hx,zero_lt_one,by simpa using hC.le,hcx⟩
  have hxs : x ≤ C*s := by
    simpa [runB,s] using (runB_cone C l hC1 hl hl' _ hcone).1.2.2.1
  have hcu : 0 ≤ C*(1-u) := mul_nonneg hC0.le (by linarith)
  have hlast : l*x+C*(1-l)*s ≤ u*x+C*(1-u)*w := by
    calc
      _ ≤ u*x+C*(1-u)*s := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hxs)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hws hcu)
  obtain ⟨_,hweighted,hweighted2⟩ := TribonacciEdgeRunBounds.six_pair_weighted_margin t h₁ hc
  change (41/37 : ℝ) * x ≤ (l+l^2)*x+l^2 at hweighted
  change (41/37 : ℝ) ≤ l*x+l at hweighted2
  have hs0 : s = l+l*x := by dsimp [s]; rw [he]
  have hunit : (l+l^2)*x+l^2 = l*x+C*(1-l)*s := by rw [he,hs0]; ring
  have hp := pair_pos C u v hC0 hu (lt_of_le_of_lt hu' hl') hv (lt_of_le_of_lt hv' hl')
  refine ⟨hp, ?_, ?_⟩
  · change (41/37 : ℝ)*x ≤ (u+C^2*(1-u)*(1-v))*x+(C*(1-u)*v)*1
    calc
      _ ≤ u*x+C*(1-u)*w := by rw [← hunit] at hlast; exact hweighted.trans hlast
      _ = _ := by dsimp [w]; ring
  · change (41/37 : ℝ)*1 ≤ (C*(1-v))*x+v*1
    have hh : (41/37 : ℝ) ≤ s := by rw [hs0,add_comm]; exact hweighted2
    dsimp [w] at hws
    linarith [hh.trans hws]

private theorem six_or_more_pairs (t : ℝ) (h₁ : 1 < t) (hc : t^3=t^2+t+1)
    (uv : List (ℝ × ℝ)) (hlen : 6 ≤ uv.length)
    (h : ∀ s ∈ uv, 0 < s.1 ∧ 0 < s.2 ∧ s.1 ≤ 1/t ∧ s.2 ≤ 1/t) :
    let ms := uv.map (fun s => pair (1/(t-1)) s.1 s.2)
    let m := pairs ms
    t < TribonacciEdgeRunBounds.positiveRoot m.a m.b m.c m.d := by
  let ms := uv.map (fun s => pair (1/(t-1)) s.1 s.2)
  have hel : ms.length = uv.length := by simp [ms]
  have hall : ∀ m ∈ ms, m.pos ∧
      nondecreasing (scale (41/37) (21/20,1)) (m.app (21/20,1)) := by
    intro m hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1,h2,h3,h4⟩ := h s hs
    exact one_pair_uniform_boost t s.1 s.2 h₁ hc h1 h2 h3 h4
  have hne : ms ≠ [] := by intro e; simp [e] at hel; omega
  have hp := list_pos ms hne (fun m hm => (hall m hm).1)
  have hr := pair_root_lower ms (21/20,1) (41/37) (by norm_num)
    (by norm_num) zero_lt_one hp.2.1 hp.2.2.1 fun m hm => by
      obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := hall m hm
      exact ⟨⟨ha.le,hb.le,hc.le,hd.le⟩,he⟩
  have hstep : (41/37 : ℝ)^6 ≤ (41/37 : ℝ)^ms.length :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact (TribonacciEdgeRunBounds.six_pair_weighted_margin t h₁ hc).1.trans_le (hstep.trans hr)

def Mat.det (m : Mat) : ℝ := m.a*m.d-m.b*m.c

theorem det_mul (m n : Mat) : (m.mul n).det = m.det*n.det := by
  simp [Mat.mul,Mat.det]
  ring

private theorem det_pair (C u v : ℝ) : (pair C u v).det = u*v := by
  simp [pair,Mat.det]
  ring

private theorem all_pairs_det_le_one (C : ℝ) (uv : List (ℝ × ℝ))
    (h : ∀ s ∈ uv, 0 ≤ s.1 ∧ s.1 ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1) :
    0 ≤ (pairs (uv.map (fun s => pair C s.1 s.2))).det ∧
      (pairs (uv.map (fun s => pair C s.1 s.2))).det ≤ 1 := by
  induction uv with
  | nil => simp [pairs,Mat.one,Mat.det]
  | cons z uv ih =>
    have hp := ih (fun s hs => h s (by simp [hs]))
    obtain ⟨ha,hb,hc,hd⟩ := h z (by simp)
    rw [List.map_cons,pairs,det_mul,det_pair]
    have hh1 := mul_nonneg ha hc
    have hh2 : z.1*z.2 ≤ 1 := by simpa using mul_le_mul hb hd hc zero_le_one
    exact ⟨mul_nonneg hh1 hp.1,by simpa using mul_le_mul hh2 hp.2 hp.1 zero_le_one⟩

private theorem twelve_or_more_runs_trace_exclusion (t : ℝ) (h₁ : 1 < t) (hc : t^3=t^2+t+1)
    (uv : List (ℝ × ℝ)) (hlen : 6 ≤ uv.length)
    (h : ∀ s ∈ uv, 0 < s.1 ∧ 0 < s.2 ∧ s.1 ≤ 1/t ∧ s.2 ≤ 1/t) :
    let m := pairs (uv.map (fun s => pair (1/(t-1)) s.1 s.2))
    m.a + m.d ≠ t + m.det/t := by
  let m := pairs (uv.map (fun s => pair (1/(t-1)) s.1 s.2))
  have hi : 1/t ≤ 1 := (div_le_iff₀ (by linarith : 0 < t)).mpr (by simpa using h₁.le)
  have hd : m.det ≤ 1 := (all_pairs_det_le_one _ uv fun s hs => by
    obtain ⟨ha,hb,hc,hd⟩ := h s hs
    exact ⟨ha.le,hc.trans hi,hb.le,hd.trans hi⟩).2
  have hd' : m.a*m.d-m.b*m.c < t^2 := hd.trans_lt (by nlinarith [sq_nonneg (t-1)])
  change m.a+m.d ≠ t+m.det/t
  intro he
  have he' := target_trace_forces_root m.a m.b m.c m.d t (by linarith) hd' he
  exact (ne_of_gt (six_or_more_pairs t h₁ hc uv hlen h)) he'

end TribonacciEdgeMany

set_option autoImplicit false
namespace TribonacciEdgeWord
open TribonacciEdgeMany

private theorem mat_eq {m n : Mat} (a : m.a=n.a) (b : m.b=n.b) (c : m.c=n.c) (d : m.d=n.d) :
    m = n := by cases m; cases n; simp_all

def run (C u : ℝ) (b : Bool) : Mat :=
  if b then ⟨1,0,C*(1-u),u⟩ else ⟨u,C*(1-u),0,1⟩
def raw (t : ℝ) (b : Bool) : Mat :=
  if b then ⟨t,0,-1,1⟩ else ⟨1,-1,0,t⟩
def normalize (lambda : ℝ) (m : Mat) : Mat :=
  ⟨lambda*m.a,-lambda*m.b,-lambda*m.c,lambda*m.d⟩
def trace (m : Mat) : ℝ := m.a + m.d

private theorem assoc (a b c : Mat) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply mat_eq <;> simp [Mat.mul] <;> ring
theorem one_mul (a : Mat) : Mat.one.mul a = a := by
  apply mat_eq <;> simp [Mat.mul,Mat.one]
theorem mul_one (a : Mat) : a.mul Mat.one = a := by
  apply mat_eq <;> simp [Mat.mul,Mat.one]

private theorem pairs_append (xs ys : List Mat) : pairs (xs++ys) = (pairs xs).mul (pairs ys) := by
  induction xs with
  | nil => simp [pairs,one_mul]
  | cons m xs ih => simp only [List.cons_append,pairs,ih,assoc]

private theorem trace_cycle (m n : Mat) : trace (m.mul n) = trace (n.mul m) := by
  simp [trace,Mat.mul]
  ring

private theorem trace_rotate_split (xs ys : List Mat) : trace (pairs (xs++ys)) = trace (pairs (ys++xs)) := by
  rw [pairs_append,pairs_append,trace_cycle]

private theorem normalize_mul (l k : ℝ) (m n : Mat) :
    normalize (l*k) (m.mul n) = (normalize l m).mul (normalize k n) := by
  apply mat_eq <;> simp [normalize,Mat.mul] <;> ring

private theorem normalize_word (l : ℝ) (xs : List Mat) :
    normalize (l^xs.length) (pairs xs) = pairs (xs.map (normalize l)) := by
  induction xs with
  | nil => apply mat_eq <;> simp [normalize,pairs,Mat.one]
  | cons m xs ih => simp only [List.length_cons,pow_succ',pairs,normalize_mul,ih,List.map_cons]

private theorem normalize_letter (t : ℝ) (ht : 1 < t) (b : Bool) :
    normalize (1/t) (raw t b) = run (1/(t-1)) (1/t) b := by
  have h : t ≠ 0 := by linarith
  have h' : t-1 ≠ 0 := by linarith
  cases b <;> apply mat_eq <;> simp [normalize,raw,run] <;> field_simp

private theorem combine_runs (C u v : ℝ) (b : Bool) :
    (run C u b).mul (run C v b) = run C (u*v) b := by
  cases b <;> apply mat_eq <;> simp [run,Mat.mul] <;> ring
private theorem empty_run (C : ℝ) (b : Bool) : run C 1 b = Mat.one := by
  cases b <;> apply mat_eq <;> simp [run,Mat.one]
private theorem repeated_letters (C l : ℝ) (n : ℕ) (b : Bool) :
    pairs (List.replicate n (run C l b)) = run C (l^n) b := by
  induction n with
  | zero => simp [pairs,empty_run]
  | succ n ih => rw [List.replicate_succ,pairs,ih,combine_runs,pow_succ']

private theorem normalized_run_pair (C u v : ℝ) :
    (run C u false).mul (run C v true) = pair C u v := by
  apply mat_eq <;> simp [run,pair,Mat.mul] <;> ring

def expand : List (ℕ × ℕ) → List Bool
  | [] => []
  | p :: ps => List.replicate p.1 false ++ List.replicate p.2 true ++ expand ps

private theorem expanded_pair_product (C l : ℝ) (uv : List (ℕ × ℕ)) :
    pairs ((expand uv).map (run C l)) =
      pairs (uv.map (fun s => pair C (l^s.1) (l^s.2))) := by
  induction uv with
  | nil => rfl
  | cons p ps ih =>
    simp only [expand,List.map_append,List.map_replicate,List.map_cons,pairs]
    rw [pairs_append,pairs_append,repeated_letters,repeated_letters,normalized_run_pair,ih]

private theorem raw_trace_of_run_expansion (t : ℝ) (ht : 1 < t) (uv : List (ℕ × ℕ)) :
    let w := expand uv
    let l : ℝ := 1/t
    let C : ℝ := 1/(t-1)
    trace (pairs (uv.map (fun s => pair C (l^s.1) (l^s.2)))) =
      l^w.length * trace (pairs (w.map (raw t))) := by
  let w := expand uv
  let l : ℝ := 1/t
  let C : ℝ := 1/(t-1)
  have h := normalize_word l (w.map (raw t))
  simp only [List.length_map,List.map_map,Function.comp_def] at h
  have hmap : (w.map (fun x => normalize l (raw t x))) = w.map (run C l) :=
    List.map_congr_left (fun x _ => normalize_letter t ht x)
  rw [hmap,expanded_pair_product] at h
  change trace (pairs (uv.map (fun s => pair C (l^s.1) (l^s.2)))) =
    l^w.length*trace (pairs (w.map (raw t)))
  rw [← h]
  simp [normalize,trace]
  ring

private theorem expanded_det (C l : ℝ) (uv : List (ℕ × ℕ)) :
    (pairs (uv.map (fun s => pair C (l^s.1) (l^s.2)))).det = l^(expand uv).length := by
  induction uv with
  | nil => simp [pairs,Mat.one,Mat.det,expand]
  | cons p ps ih =>
    simp only [List.map_cons,pairs,det_mul,det_pair,ih,expand,List.length_append,List.length_replicate]
    rw [pow_add,pow_add]

theorem trace_exclusion_transfer (t : ℝ) (ht : 1 < t) (uv : List (ℕ × ℕ))
    (h : let m := pairs (uv.map (fun s => pair (1/(t-1)) ((1/t)^s.1) ((1/t)^s.2)))
         trace m ≠ t + m.det/t) :
    let w := expand uv
    trace (pairs (w.map (raw t))) ≠ 1/t + t^(w.length+1) := by
  let w := expand uv
  let l : ℝ := 1/t
  have hnil : t ≠ 0 := by linarith
  have hlt : l*t = 1 := (div_mul_cancel₀ 1 hnil)
  have he : l^w.length * t^(w.length+1) = t := by
    rw [pow_succ,← mul_assoc,← mul_pow,hlt,one_pow,_root_.one_mul]
  change trace (pairs (w.map (raw t))) ≠ 1/t+t^(w.length+1)
  intro hf
  apply h
  rw [expanded_det,raw_trace_of_run_expansion t ht uv]
  change l^w.length * trace (pairs (w.map (raw t))) = t + l^w.length/t
  rw [hf,mul_add,he]
  dsimp [l]
  ring

theorem raw_two_run_trace_exclusion (t : ℝ) (h₁ : 1 < t) (h₂ : t < 2)
    (hc : t^3=t^2+t+1) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    let w := expand [(i,j)]
    trace (pairs (w.map (raw t))) ≠ 1/t + t^(w.length+1) := by
  apply trace_exclusion_transfer t h₁
  have hpos : 0 < 1/t := div_pos zero_lt_one (by linarith)
  have hlt : 1/t < 1 := (div_lt_iff₀ (by linarith : 0 < t)).mpr (by simpa using h₁)
  have h := TribonacciEdgeCone.two_run_trace_exclusion t ((1/t)^i) ((1/t)^j) h₁ h₂ hc
    (pow_pos hpos _) (pow_lt_one₀ hpos.le hlt hi.ne') (pow_pos hpos _) (pow_lt_one₀ hpos.le hlt hj.ne')
  simp only [List.map_cons,List.map_nil,pairs,mul_one,det_pair]
  simpa only [trace,pair] using h

theorem raw_many_run_trace_exclusion (t : ℝ) (h₁ : 1 < t) (hc : t^3=t^2+t+1)
    (uv : List (ℕ × ℕ)) (hlen : 6 ≤ uv.length)
    (hpos : ∀ s ∈ uv, 0 < s.1 ∧ 0 < s.2) :
    let w := expand uv
    trace (pairs (w.map (raw t))) ≠ 1/t + t^(w.length+1) := by
  apply trace_exclusion_transfer t h₁
  let f : ℕ × ℕ → ℝ × ℝ := fun s => ((1/t)^s.1,(1/t)^s.2)
  have hpos' : 0 < 1/t := div_pos zero_lt_one (by linarith)
  have hlt : 1/t < 1 := (div_lt_iff₀ (by linarith : 0 < t)).mpr (by simpa using h₁)
  have he : ∀ s ∈ uv.map f, 0 < s.1 ∧ 0 < s.2 ∧ s.1 ≤ 1/t ∧ s.2 ≤ 1/t := by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hi,hj⟩ := hpos n hn
    exact ⟨pow_pos hpos' _,pow_pos hpos' _,
      (by simpa [f,pow_one] using pow_le_pow_of_le_one hpos'.le hlt.le hi),
      (by simpa [f,pow_one] using pow_le_pow_of_le_one hpos'.le hlt.le hj)⟩
  simpa only [List.map_map,Function.comp_def,trace,f] using
    twelve_or_more_runs_trace_exclusion t h₁ hc (uv.map f) (by simpa using hlen) he

end TribonacciEdgeWord

namespace TribonacciCycle

def expand : List (Nat × Nat) → List Bool
  | [] => []
  | p :: ps => List.replicate p.1 false ++ List.replicate p.2 true ++ expand ps

private theorem right_parse (ys : List Bool) :
    ∃ i j ps, 0 < j ∧
      (∀ q ∈ ps, 0 < q.1 ∧ 0 < q.2) ∧
      ys ++ [true] = expand ((i,j)::ps) := by
  induction ys with
  | nil => exact ⟨0,1,[],by decide,by simp,by simp [expand]⟩
  | cons b ys ih =>
    obtain ⟨i,j,ps,hj,hps,he⟩ := ih
    cases b
    · refine ⟨i+1,j,ps,hj,hps,?_⟩
      simpa [expand,List.replicate_succ] using congrArg (false :: ·) he
    · cases i with
      | zero =>
        refine ⟨0,j+1,ps,by omega,hps,?_⟩
        simpa [expand,List.replicate_succ] using congrArg (true :: ·) he
      | succ i =>
        refine ⟨0,1,(i+1,j)::ps,by decide,?_,?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl|hq
          · exact ⟨by omega,hj⟩
          · exact hps q hq
        · simpa [expand] using congrArg (true :: ·) he

private theorem descending_or_sorted (w : List Bool) :
    (∃ p q, w = p ++ true :: false :: q) ∨
      ∃ i j, w = List.replicate i false ++ List.replicate j true := by
  induction w with
  | nil => exact Or.inr ⟨0,0,rfl⟩
  | cons b w ih =>
    rcases ih with ⟨p,q,hw⟩|⟨i,j,hw⟩
    · exact Or.inl ⟨b::p,q,by rw [hw]; rfl⟩
    · cases b
      · exact Or.inr ⟨i+1,j,by simp [hw,List.replicate_succ]⟩
      · cases i with
        | zero => exact Or.inr ⟨0,j+1,by simp [hw,List.replicate_succ]⟩
        | succ i =>
          exact Or.inl ⟨[],List.replicate i false ++ List.replicate j true,
            by simp [hw,List.replicate_succ]⟩

private theorem cyclic_group (w : List Bool) (ha : false ∈ w) (hb : true ∈ w) :
    ∃ k l ps, w = k ++ l ∧ l ++ k = expand ps ∧
      ps ≠ [] ∧ (∀ q ∈ ps, 0 < q.1 ∧ 0 < q.2) := by
  rcases descending_or_sorted w with ⟨p,q,hw⟩|⟨i,j,hw⟩
  · obtain ⟨n,m,rs,hm,hr,he⟩ := right_parse (q++p)
    refine ⟨p++[true],false::q,(n+1,m)::rs,?_,?_,by simp,?_⟩
    · simpa [List.append_assoc] using hw
    · simpa [expand,List.replicate_succ,List.append_assoc] using congrArg (false :: ·) he
    · intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨by omega,hm⟩
      · exact hr a h
  · have h1 : i ≠ 0 := by
      intro hi
      simp [hw,hi] at ha
    have h2 : j ≠ 0 := by
      intro hj
      simp [hw,hj] at hb
    refine ⟨[],w,[(i,j)],by simp,?_,by simp,?_⟩
    · simpa [expand] using hw
    · intro a h
      simp only [List.mem_singleton] at h
      subst a
      exact ⟨by omega,by omega⟩

private theorem cyclic_exclusion {α : Type} (obs : List Bool → α) (target : Nat → α)
    (hcycle : ∀ k l : List Bool, obs (k++l) = obs (l++k))
    (hruns : ∀ ps : List (Nat × Nat), ps ≠ [] →
      (∀ q ∈ ps, 0 < q.1 ∧ 0 < q.2) →
      obs (expand ps) ≠ target (expand ps).length)
    (w : List Bool) (ha : false ∈ w) (hb : true ∈ w) : obs w ≠ target w.length := by
  obtain ⟨k,l,ps,hkl,hex,hne,hp⟩ := cyclic_group w ha hb
  rw [hkl,hcycle,show (k++l).length = (l++k).length by simp [Nat.add_comm],hex]
  exact hruns ps hne hp

end TribonacciCycle

namespace TribonacciEdgeWord
open TribonacciEdgeMany

private theorem expand_eq (ps : List (Nat × Nat)) : TribonacciCycle.expand ps = expand ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [TribonacciCycle.expand,expand,ih]

theorem raw_trace_mixed_exclusion (t : ℝ)
    (hruns : ∀ ps : List (Nat × Nat), ps ≠ [] →
      (∀ q ∈ ps, 0 < q.1 ∧ 0 < q.2) →
      trace (pairs ((expand ps).map (raw t))) ≠ 1/t + t^((expand ps).length+1))
    (w : List Bool) (ha : false ∈ w) (hb : true ∈ w) :
    trace (pairs (w.map (raw t))) ≠ 1/t+t^(w.length+1) := by
  apply TribonacciCycle.cyclic_exclusion (fun v => trace (pairs (v.map (raw t))))
    (fun n => 1/t+t^(n+1)) _ _ w ha hb
  · intro k l
    simp only [List.map_append]
    exact trace_rotate_split _ _
  · intro ps hne hpos
    simpa only [expand_eq] using hruns ps hne hpos

end TribonacciEdgeWord

open TribonacciEdgeRunBounds
namespace TribonacciEdgeCone
private theorem right_root_witness (a b c d : ℝ) (hb : 0 < b) (hc : 0 < c) :
    let r := positiveRoot a b c d
    0 < r-d ∧ a*(r-d)+b*c=r*(r-d) ∧ c*(r-d)+d*c=r*c := by
  have hs : positiveRoot d b c a = positiveRoot a b c d := by
    unfold positiveRoot
    rw [show (d-a)^2=(a-d)^2 by ring]
    ring
  have he := root_left_witness d b c a hb hc
  dsimp only at he ⊢
  rw [hs] at he
  exact ⟨he.1,by linarith [he.2],by ring⟩

private theorem right_root_interior (C a b c d : ℝ) (hC : 1 < C) (hb : 0 < b) (hc : 0 < c)
    (hl : a*(1/C)+b > (1/C)*(c*(1/C)+d))
    (hu : a*C+b < C*(c*C+d)) :
    let r := positiveRoot a b c d
    inInterior C (r-d,c) := by
  let r := positiveRoot a b c d
  obtain ⟨hp,he,_⟩ := right_root_witness a b c d hb hc
  change 0 < r-d at hp
  change a*(r-d)+b*c=r*(r-d) at he
  let z := (r-d)/c
  have hz : 0 < z := div_pos hp hc
  have hzmul : c*z=r-d := by dsimp [z]; field_simp
  have h0 : c*z^2+(d-a)*z-b=0 := by
    have hz0 : (c*z^2+(d-a)*z-b)*c = (0 : ℝ)*c := by
      calc
        (c*z^2+(d-a)*z-b)*c = (c*z)*(c*z)+(d-a)*(c*z)-b*c := by ring
        _ = _ := by rw [hzmul]; nlinarith [he]
    exact mul_right_cancel₀ hc.ne' hz0
  have hfactor (x : ℝ) : c*x^2+(d-a)*x-b = (x-z)*(c*x+b/z) := by
    have hlin : c*z + (d-a)=b/z := (eq_div_iff hz.ne').mpr (by nlinarith [h0])
    rw [← hlin]
    nlinarith [h0]
  have hC0 : 0 < C := by linarith
  have hL : 1/C < z := by
    have hneg : (1/C-z)*(c*(1/C)+b/z)<0 := by rw [← hfactor]; nlinarith
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (mul_nonneg hc.le (div_nonneg zero_le_one hC0.le)) (div_nonneg hb.le hz.le)))) hneg
  have hU : z < C := by
    have hpos : 0 < (C-z)*(c*C+b/z) := by rw [← hfactor]; nlinarith
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (add_nonneg (mul_nonneg hc.le hC0.le) (div_nonneg hb.le hz.le)))) hpos
  change inInterior C (r-d,c)
  simp only [inInterior]
  exact ⟨hp,hc,by nlinarith [mul_lt_mul_of_pos_left hU hc],
    by have hL' := (div_lt_iff₀ hC0).mp hL
       nlinarith [mul_lt_mul_of_pos_left hL' hc]⟩

end TribonacciEdgeCone

namespace TribonacciEdgeCone

private theorem interior_inCone {C : ℝ} {z : ℝ × ℝ} (h : inInterior C z) : inCone C z :=
  ⟨h.1,h.2.1,h.2.2.1.le,h.2.2.2.le⟩

private theorem runA_cone_closed (C u : ℝ) (hC : 1 < C) (hu : 0 ≤ u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) : inCone C (runA C u z) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    rcases hz with ⟨hx,hy,_,_⟩
    have hC' : 0 < C := by linarith
    simp [runA,inCone,hy,mul_pos hC' hy]
    nlinarith [mul_nonneg (show 0 ≤ C*C-1 by nlinarith) hy.le]
  · exact (runA_cone C u hC h hu' z hz).1

private theorem runB_cone_closed (C u : ℝ) (hC : 1 < C) (hu : 0 ≤ u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) : inCone C (runB C u z) := by
  have hs := runA_cone_closed C u hC hu hu' (z.2,z.1) ⟨hz.2.1,hz.1,hz.2.2.2,hz.2.2.1⟩
  exact ⟨hs.2.1,hs.1,hs.2.2.2,hs.2.2.1⟩

private theorem weak_reversed_parameters (C u v : ℝ) (h : v ≤ u) (z : ℝ × ℝ)
    (hz : inCone C z) :
    nondecreasing (runA C u z) (runA C v z) ∧
      nondecreasing (runB C u z) (runB C v z) := by
  rcases hz with ⟨_,_,hx,hy⟩
  have ha := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)
  have hb := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
  exact ⟨⟨by dsimp [runA]; nlinarith,le_rfl⟩,
    ⟨le_rfl,by dsimp [runB]; nlinarith⟩⟩

private theorem runA_order (C u : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (z w : ℝ × ℝ) (h : nondecreasing z w) :
    nondecreasing (runA C u z) (runA C u w) :=
  ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 hu)
    (mul_le_mul_of_nonneg_left h.2 (mul_nonneg hC (sub_nonneg.mpr hu'))),h.2⟩
private theorem runB_order (C u : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (z w : ℝ × ℝ) (h : nondecreasing z w) :
    nondecreasing (runB C u z) (runB C u w) :=
  ⟨h.1,add_le_add (mul_le_mul_of_nonneg_left h.2 hu)
    (mul_le_mul_of_nonneg_left h.1 (mul_nonneg hC (sub_nonneg.mpr hu')))⟩
end TribonacciEdgeCone

namespace TribonacciEdgeMany
open TribonacciEdgeCone

private theorem pair_app (C u v : ℝ) (z : ℝ × ℝ) :
    (pair C u v).app z = runA C u (runB C v z) := by
  apply Prod.ext <;> simp [Mat.app,pair,runA,runB] <;> ring

private theorem weak_pair_parameters (C u v u' v' : ℝ) (hC : 1 < C)
    (hu' : 0 ≤ u') (hu : u' ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv' : v' ≤ v) (hv1 : v < 1)
    (z : ℝ × ℝ) (hz : inCone C z) :
    nondecreasing ((pair C u v).app z) ((pair C u' v').app z) := by
  simp only [pair_app]
  have hb := (weak_reversed_parameters C v v' hv' z hz).2
  have ha := (weak_reversed_parameters C u u' hu _ (runB_cone_closed C v hC hv0 hv1 z hz)).1
  have hb' := runA_order C u' (by linarith) hu' (by linarith) _ _ hb
  exact ⟨ha.1.trans hb'.1,ha.2.trans hb'.2⟩

private theorem strict_then_weak {x y z : ℝ × ℝ} (h : strictSome x y) (hh : nondecreasing y z) :
    strictSome x z :=
  ⟨⟨h.1.1.trans hh.1,h.1.2.trans hh.2⟩,
    h.2.elim (fun a => Or.inl (a.trans_le hh.1)) (fun b => Or.inr (b.trans_le hh.2))⟩

private theorem strict_pair_parameters (C u v u' v' : ℝ) (hC : 1 < C)
    (hu' : 0 < u') (hu : u' ≤ u) (hu1 : u < 1)
    (hv' : 0 < v') (hv : v' ≤ v) (hv1 : v < 1)
    (hlt : u' < u ∨ v' < v) (z : ℝ × ℝ) (hz : inInterior C z) :
    strictSome ((pair C u v).app z) ((pair C u' v').app z) := by
  simp only [pair_app]
  have hbV := (runB_cone C v hC (hv'.trans_le hv) hv1 z (interior_inCone hz)).2.2 hz.2.2.2
  rcases hlt with ha|hb
  · apply strict_then_weak (z := runA C u' (runB C v' z))
      ((reversed_run_parameters C u u' ha _ hbV).1)
    exact runA_order C u' (by linarith) hu'.le (by linarith) _ _
      (weak_reversed_parameters C v v' hv z (interior_inCone hz)).2
  · have hs := (reversed_run_parameters C v v' hb z hz).2
    have hs' := runA_preserves_strict_order C u (by linarith) (hu'.trans_le hu) hu1.le _ _ hs
    have hV' := (runB_cone C v' hC hv' (hv.trans_lt hv1) z (interior_inCone hz)).1
    exact strict_then_weak hs' (weak_reversed_parameters C u u' hu _ hV').1

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeCone TribonacciEdgeRunBounds

noncomputable def Mat.root (m : Mat) : ℝ := positiveRoot m.a m.b m.c m.d

private theorem strict_root_of_action (C : ℝ) (hC : 1 < C) (m n : Mat)
    (hm : m.pos) (hn : n.pos)
    (hmi : ∀ v, inCone C v → inInterior C (m.app v))
    (horder : ∀ v, inInterior C v → strictSome (m.app v) (n.app v)) :
    m.root < n.root := by
  have hc0 : 0 < C := by linarith
  have hlc : inCone C (1/C,1) := by
    have hmul : (1/C)*C=1 := div_mul_cancel₀ 1 hc0.ne'
    have hC2 : 1 ≤ C*C := by nlinarith
    refine ⟨div_pos zero_lt_one hc0, by norm_num, ?_, ?_⟩
    · simpa using (div_le_iff₀ hc0).mpr hC2
    · simpa [mul_comm C] using hmul.ge
  have huc : inCone C (C,1) := by
    refine ⟨hc0,by norm_num,by simp,?_⟩
    simp
    nlinarith
  have hl := (hmi (1/C,1) hlc).2.2.2
  have hu := (hmi (C,1) huc).2.2.1
  simp only [Mat.app, mul_one] at hl hu
  have hl' := mul_lt_mul_of_pos_left hl (div_pos zero_lt_one hc0)
  rw [← _root_.mul_assoc,div_mul_cancel₀ 1 hc0.ne',one_mul] at hl'
  have he := right_root_interior C m.a m.b m.c m.d hC hm.2.1 hm.2.2.1 hl' hu
  change inInterior C (m.root-m.d,m.c) at he
  rcases right_root_witness m.a m.b m.c m.d hm.2.1 hm.2.2.1 with ⟨_,ha,hb⟩
  let v := (m.root-m.d,m.c)
  have hev : m.app v = scale m.root v := Prod.ext ha hb
  have hs := horder v he
  rw [hev] at hs
  exact (root_compare _ _ _ _ v.1 v.2 m.root hn.2.1 hn.2.2.1 he.1 he.2.1).2.2 hs

private theorem weak_root_upper_of_action (m : Mat) (hm : m.nonneg) (x y k : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (h : nondecreasing (m.app (x,y)) (scale k (x,y))) : m.root ≤ k := by
  have h₁ : m.b*y ≤ (k-m.a)*x := by
    have h₁ := h.1
    change m.a*x+m.b*y ≤ k*x at h₁
    linarith
  have h₂ : m.c*x ≤ (k-m.d)*y := by
    have h₂ := h.2
    change m.c*x+m.d*y ≤ k*y at h₂
    linarith
  have ha : 0 ≤ k-m.a := nonneg_of_mul_nonneg_left
    ((mul_nonneg hm.2.1 hy.le).trans h₁) hx
  have hd : 0 ≤ k-m.d := nonneg_of_mul_nonneg_left
    ((mul_nonneg hm.2.2.1 hx.le).trans h₂) hy
  have hmul := mul_le_mul h₁ h₂ (mul_nonneg hm.2.2.1 hx.le) (mul_nonneg ha hx.le)
  have hpol : m.b*m.c ≤ (k-m.a)*(k-m.d) := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    calc
      (m.b*m.c)*(x*y) = (m.b*y)*(m.c*x) := by ring
      _ ≤ _ := hmul.trans_eq (by ring)
  let D := (m.a-m.d)^2+4*m.b*m.c
  let q := Real.sqrt D
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hm.2.1) hm.2.2.1)
  have hq : q^2=D := Real.sq_sqrt hD
  have hqb : q ≤ 2*k-(m.a+m.d) := by
    by_contra! hn
    have hs : 0 < q+(2*k-(m.a+m.d)) := by linarith
    have hg : 0 < (q-(2*k-(m.a+m.d)))*(q+(2*k-(m.a+m.d))) :=
      mul_pos (sub_pos.mpr hn) hs
    dsimp [D] at hq
    nlinarith
  change (m.a+m.d+q)/2 ≤ k
  linarith

private theorem weak_root_lower_of_action (m : Mat) (hm : m.nonneg) (x y k : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (h : nondecreasing (scale k (x,y)) (m.app (x,y))) : k ≤ m.root := by
  let D := (m.a-m.d)^2+4*m.b*m.c
  let q := Real.sqrt D
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hm.2.1) hm.2.2.1)
  have hq : q^2=D := Real.sq_sqrt hD
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hAbs : |m.a-m.d| ≤ q := by
    rw [abs_le]
    constructor <;> by_contra! hh
    · have hs : 0 < (m.d-m.a-q)*(m.d-m.a+q) :=
        mul_pos (by linarith) (by linarith)
      dsimp [D] at hq
      nlinarith [mul_nonneg hm.2.1 hm.2.2.1]
    · have hs : 0 < (m.a-m.d-q)*(m.a-m.d+q) :=
        mul_pos (by linarith) (by linarith)
      dsimp [D] at hq
      nlinarith [mul_nonneg hm.2.1 hm.2.2.1]
  have hab := abs_le.mp hAbs
  change k ≤ (m.a+m.d+q)/2
  by_cases ha : k ≤ m.a
  · linarith [hab.2]
  by_cases hd : k ≤ m.d
  · linarith [hab.1]
  have h₁ : (k-m.a)*x ≤ m.b*y := by
    have h₁ := h.1
    change k*x ≤ m.a*x+m.b*y at h₁
    linarith
  have h₂ : (k-m.d)*y ≤ m.c*x := by
    have h₂ := h.2
    change k*y ≤ m.c*x+m.d*y at h₂
    linarith
  have hmul := mul_le_mul h₁ h₂
      (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hd)) hy.le) (mul_nonneg hm.2.1 hy.le)
  have hpol : (k-m.a)*(k-m.d) ≤ m.b*m.c := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    calc
      ((k-m.a)*(k-m.d))*(x*y) = ((k-m.a)*x)*((k-m.d)*y) := by ring
      _ ≤ _ := hmul.trans_eq (by ring)
  by_contra! hn
  have hs : 0 < (2*k-(m.a+m.d)-q)*(2*k-(m.a+m.d)+q) :=
    mul_pos (by linarith) (by linarith)
  dsimp [D] at hq
  nlinarith

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeCone

def ParamBox (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
def FiniteBox (p : ℝ × ℝ) : Prop := 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1
def Fits (p q : ℝ × ℝ) : Prop := q.1 ≤ p.1 ∧ q.2 ≤ p.2
def pm (C : ℝ) (ps : List (ℝ × ℝ)) : Mat :=
  pairs (ps.map (fun p => pair C p.1 p.2))

private theorem app_id (v : ℝ × ℝ) : Mat.one.app v = v := by
  apply Prod.ext <;> simp [Mat.app,Mat.one]
private theorem pm_nil (C : ℝ) : pm C [] = Mat.one := rfl
theorem pm_cons (C : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    pm C (p::ps) = (pair C p.1 p.2).mul (pm C ps) := rfl

private theorem interior_tail (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, FiniteBox p) (z : ℝ × ℝ) (hz : inInterior C z) :
    inInterior C ((pm C ps).app z) := by
  induction ps with
  | nil => simpa only [pm_nil,app_id] using hz
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    have h := ih (fun q hq => hp q (by simp [hq]))
    exact (alternating_pair_interior C p.1 p.2 hC hu hu' hv hv' _ (interior_inCone h)).1

private theorem positive_product (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hne : ps ≠ []) (hp : ∀ p ∈ ps, FiniteBox p) : (pm C ps).pos := by
  apply list_pos
  · intro h
    apply hne
    exact List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h)
  · intro m hm
    obtain ⟨p,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hu,hu',hv,hv'⟩ := hp p hq
    exact pair_pos C p.1 p.2 (by linarith) hu hu' hv hv'

private theorem product_maps_inside (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hne : ps ≠ []) (hp : ∀ p ∈ ps, FiniteBox p) (z : ℝ × ℝ) (hz : inCone C z) :
    inInterior C ((pm C ps).app z) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    apply (alternating_pair_interior C p.1 p.2 hC hu hu' hv hv' _ ?_).1
    by_cases he : ps = []
    · simpa [he,pm_nil,app_id] using hz
    · exact interior_inCone (ih he (fun q hq => hp q (by simp [hq])))

private theorem pair_nonneg_box (C : ℝ) (hC : 1 < C) (p : ℝ × ℝ) (hp : ParamBox p) :
    (pair C p.1 p.2).nonneg := by
  rcases hp with ⟨a,b,c,d⟩
  have hC' : 0 ≤ C := by linarith
  have hb := sub_nonneg.mpr b.le
  have hd := sub_nonneg.mpr d.le
  exact ⟨add_nonneg a (mul_nonneg (mul_nonneg (sq_nonneg C) hb) hd),
    mul_nonneg (mul_nonneg hC' hb) c,mul_nonneg hC' hd,c⟩

private theorem pair_fbox (p : ℝ × ℝ) (hp : FiniteBox p) : ParamBox p :=
  ⟨hp.1.le,hp.2.1,hp.2.2.1.le,hp.2.2.2⟩

private theorem closed_tail (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, ParamBox p) (z : ℝ × ℝ) (hz : inCone C z) :
    inCone C ((pm C ps).app z) := by
  induction ps with
  | nil => simpa only [pm_nil,app_id] using hz
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    exact runA_cone_closed C p.1 hC hu hu' _
      (runB_cone_closed C p.2 hC hv hv' _ (ih (fun q hq => hp q (by simp [hq]))))

private theorem weak_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, ParamBox p)
    (hq : ∀ q ∈ qs, ParamBox q) (z : ℝ × ℝ) (hz : inCone C z) :
    nondecreasing ((pm C ps).app z) ((pm C qs).app z) := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | @cons p q ps qs hfit htail ih =>
    have hp0 := hp p (by simp)
    have hq0 := hq q (by simp)
    have hpt : ∀ b ∈ ps, ParamBox b := fun b hb => hp b (by simp [hb])
    have hqt : ∀ b ∈ qs, ParamBox b := fun b hb => hq b (by simp [hb])
    simp only [pm_cons,mul_app]
    have h₁ := weak_pair_parameters C p.1 p.2 q.1 q.2 hC hq0.1 hfit.1 hp0.2.1
      hp0.2.2.1 hfit.2 hp0.2.2.2 _ (closed_tail C hC ps hpt z hz)
    have h₂ := ordered (pair C q.1 q.2) (pair_nonneg_box C hC q hq0) _ _
      (ih hpt hqt)
    exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

private theorem pair_preserves_strict (C : ℝ) (hC : 1 < C) (q : ℝ × ℝ) (h : FiniteBox q)
    (v w : ℝ × ℝ) (hv : strictSome v w) : strictSome ((pair C q.1 q.2).app v) ((pair C q.1 q.2).app w) := by
  simp only [pair_app]
  exact runA_preserves_strict_order C q.1 (by linarith) h.1 h.2.1.le _ _
    (runB_preserves_strict_order C q.2 (by linarith) h.2.2.1 h.2.2.2.le _ _ hv)

private theorem strict_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p)
    (hq : ∀ q ∈ qs, FiniteBox q) (hne : ps ≠ qs)
    (z : ℝ × ℝ) (hz : inInterior C z) :
    strictSome ((pm C ps).app z) ((pm C qs).app z) := by
  induction h with
  | nil => contradiction
  | @cons p q ps qs hfit htail ih =>
    have hp0 := hp p (by simp)
    have hq0 := hq q (by simp)
    have hpt : ∀ b ∈ ps, FiniteBox b := fun b hb => hp b (by simp [hb])
    have hqt : ∀ b ∈ qs, FiniteBox b := fun b hb => hq b (by simp [hb])
    simp only [pm_cons,mul_app]
    by_cases he : p = q
    · subst q
      exact pair_preserves_strict C hC p hp0 _ _
        (ih hpt hqt (fun hh => hne (by rw [hh])))
    · have hl : q.1 < p.1 ∨ q.2 < p.2 := by
        by_contra! h
        exact he (Prod.ext (hfit.1.antisymm h.1).symm (hfit.2.antisymm h.2).symm)
      have h₁ := strict_pair_parameters C p.1 p.2 q.1 q.2 hC hq0.1 hfit.1 hp0.2.1
        hq0.2.2.1 hfit.2 hp0.2.2.2 hl _ (interior_tail C hC ps hpt z hz)
      have h₂ := ordered (pair C q.1 q.2) (pair_nonneg_box C hC q (pair_fbox q hq0)) _ _
        (weak_products C hC ps qs htail (fun b hb => pair_fbox b (hpt b hb))
          (fun b hb => pair_fbox b (hqt b hb)) z (interior_inCone hz))
      exact strict_then_weak h₁ h₂

private theorem mul_nonnegative (m n : Mat) (hm : m.nonneg) (hn : n.nonneg) :
    (m.mul n).nonneg := by
  rcases hm with ⟨a,b,c,d⟩
  rcases hn with ⟨e,f,g,h⟩
  exact ⟨add_nonneg (mul_nonneg a e) (mul_nonneg b g),
    add_nonneg (mul_nonneg a f) (mul_nonneg b h),
    add_nonneg (mul_nonneg c e) (mul_nonneg d g),
    add_nonneg (mul_nonneg c f) (mul_nonneg d h)⟩

theorem nonnegative_products (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, ParamBox p) : (pm C ps).nonneg := by
  induction ps with
  | nil => simp [pm_nil,Mat.one,Mat.nonneg]
  | cons p ps ih =>
    rw [pm_cons]
    exact mul_nonnegative _ _ (pair_nonneg_box C hC p (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

private theorem root_interior_vector (C : ℝ) (hC : 1 < C) (m : Mat)
    (hm : m.pos) (hmi : ∀ v, inCone C v → inInterior C (m.app v)) :
    ∃ v, inInterior C v ∧ m.app v = scale m.root v := by
  have hc0 : 0 < C := by linarith
  have hlc : inCone C (1/C,1) := by
    have hmul : (1/C)*C=1 := div_mul_cancel₀ 1 hc0.ne'
    have hC2 : 1 ≤ C*C := by nlinarith
    refine ⟨div_pos zero_lt_one hc0, by norm_num, ?_, ?_⟩
    · simpa using (div_le_iff₀ hc0).mpr hC2
    · simpa [mul_comm C] using hmul.ge
  have huc : inCone C (C,1) := by
    refine ⟨hc0,by norm_num,by simp,?_⟩
    simp
    nlinarith
  have hl := (hmi (1/C,1) hlc).2.2.2
  have hu := (hmi (C,1) huc).2.2.1
  simp only [Mat.app, mul_one] at hl hu
  have hl' := mul_lt_mul_of_pos_left hl (div_pos zero_lt_one hc0)
  rw [← _root_.mul_assoc,div_mul_cancel₀ 1 hc0.ne',one_mul] at hl'
  rcases right_root_witness m.a m.b m.c m.d hm.2.1 hm.2.2.1 with ⟨_,ha,hb⟩
  exact ⟨(m.root-m.d,m.c),right_root_interior C m.a m.b m.c m.d hC hm.2.1 hm.2.2.1 hl' hu,
    Prod.ext ha hb⟩

theorem weak_root_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ)) (hne : ps ≠ [])
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p) (hq : ∀ q ∈ qs, ParamBox q) :
    (pm C ps).root ≤ (pm C qs).root := by
  obtain ⟨v,hv,he⟩ := root_interior_vector C hC _ (positive_product C hC ps hne hp)
    (product_maps_inside C hC ps hne hp)
  obtain ⟨x,y⟩ := v
  have hh := weak_products C hC ps qs h (fun p hp' => pair_fbox p (hp p hp'))
    hq (x,y) (interior_inCone hv)
  rw [he] at hh
  exact weak_root_lower_of_action _ (nonnegative_products C hC qs hq) x y _ hv.1 hv.2.1 hh

theorem strict_root_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (hpne : ps ≠ []) (hqne : qs ≠ [])
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p) (hq : ∀ q ∈ qs, FiniteBox q)
    (hne : ps ≠ qs) : (pm C ps).root < (pm C qs).root :=
  strict_root_of_action C hC _ _ (positive_product C hC ps hpne hp)
    (positive_product C hC qs hqne hq) (product_maps_inside C hC ps hpne hp)
    (strict_products C hC ps qs h hp hq hne)

end TribonacciEdgeMany
