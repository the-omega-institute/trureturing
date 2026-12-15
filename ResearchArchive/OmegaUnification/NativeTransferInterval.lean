import NativeTransferJet
namespace NativeTransferInterval
open NativeTransferJet NativeTransferRoot NativeTransferBounds NativeTransferBox
open NativeTransferLambda NativeTransferFive NativeTransferFirst NativeTransferSecond
open NativeTransferDiff NativeTransferClear Metric
noncomputable section

structure P (x l u : ℝ) : Prop where
  pos : 0 ≤ l
  bounds : l ≤ x ∧ x ≤ u

variable {x y l u m n : ℝ}
theorem P.mul (p : P x l u) (q : P y m n) : P (x*y) (l*m) (u*n) :=
  ⟨mul_nonneg p.pos q.pos,prod _ _ _ _ _ _ p.pos q.pos p.bounds q.bounds⟩
theorem P.add (p : P x l u) (q : P y m n) : P (x+y) (l+m) (u+n) :=
  ⟨add_nonneg p.pos q.pos,add_le_add p.bounds.1 q.bounds.1,add_le_add p.bounds.2 q.bounds.2⟩
theorem P.sq (p : P x l u) : P (x^2) (l^2) (u^2) := by
  simpa only [pow_two] using p.mul p
theorem num (i : ℕ) : P (i:ℝ) i i := ⟨by positivity,le_rfl,le_rfl⟩
theorem two : P 2 2 2 := by exact ⟨by norm_num,le_rfl,le_rfl⟩

theorem P.sixB {v w r s t q : ℝ} (p : P x l u) (a : P y m n) (d : P v r s) (e : P w t q) :
    P (six x y v w) (six l m r t) (six u n s q) :=
  ((((((p.add (two.mul a)).sq.add (p.add (two.mul d)).sq).add
    (p.add (two.mul e)).sq).add (a.add (two.mul d)).sq).add
    (a.add (two.mul e)).sq).add (d.add (two.mul e)).sq)

theorem P.fourB {v w r s t q : ℝ} (p : P x l u) (a : P y m n) (d : P v r s) (e : P w t q) :
    P (four x y v w) (four l m r t) (four u n s q) :=
  ((((p.add two).sq.add (a.add two).sq).add (d.add two).sq).add (e.add two).sq)

theorem root3 : P (Real.sqrt 3) 1.732050807 1.732050808 := by
  refine ⟨by norm_num,?_,?_⟩ <;> linarith [NativeTransferCenter.sqrt_bounds]

theorem budgets (z : E) (hz : z ∈ closedBall center radius) :
    P (a z) 0.802664075 0.802664080 ∧ P (b z) 1.052541787 1.052541795 ∧
    P (c z) 1.197792461 1.197792463 := by
  obtain ⟨x,y,_⟩ := tight z hz
  have sx := prod _ _ _ _ _ _ (by norm_num) (by norm_num) root3.bounds x
  have sy := prod _ _ _ _ _ _ (by norm_num) (by norm_num) root3.bounds y
  unfold a b c
  refine ⟨⟨by norm_num,?_,?_⟩,⟨by norm_num,?_,?_⟩,⟨by norm_num,?_,?_⟩⟩ <;> linarith

theorem one : P 1 1 1 := ⟨by norm_num,le_rfl,le_rfl⟩
theorem fourN : P 4 4 4 := ⟨by norm_num,le_rfl,le_rfl⟩
theorem coords8 (z : E) (hz : z ∈ closedBall center radius) :
    P (z 3) 0.603785275 0.603785276 ∧
    P (z 4) 0.460515076 0.460515077 ∧
    P (z 5) 0.561486187 0.561486188 ∧
    P (z 6) 0.719168945 0.719168946 ∧
    P (z 7) 0.543536890 0.543536891 ∧
    P (z 8) 0.632599365 0.632599366 ∧
    P (z 9) 0.756568642 0.756568643 ∧
    P (z 10) 0.940968405 0.940968406 := by
  obtain ⟨u,v,w⟩ := coords z hz
  obtain ⟨p,q,r,s⟩ := coords5 z hz
  have h := (norm_le_pi_norm (z-center) 3).trans
    (show ‖z-center‖ ≤ radius by rw [← dist_eq_norm]; exact hz)
  norm_num [Pi.sub_apply,Real.norm_eq_abs,abs_le,center,radius] at h
  refine ⟨⟨by norm_num,?_,?_⟩,⟨by norm_num,u⟩,
    ⟨by norm_num,v⟩,
    ⟨by norm_num,w⟩,
    ⟨by norm_num,p⟩,
    ⟨by norm_num,q⟩,
    ⟨by norm_num,r⟩,
    ⟨by norm_num,s⟩⟩ <;> linarith

theorem P.limit (p : P x l u) (h : m ≤ l) (k : u ≤ n) : m ≤ x ∧ x ≤ n :=
  ⟨h.trans p.bounds.1,p.bounds.2.trans k⟩

#print axioms coords8
end
end NativeTransferInterval
