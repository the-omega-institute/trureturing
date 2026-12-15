import NativeTransferFirst
namespace NativeTransferSecond
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferPerron NativeTransferBudget
open NativeTransferSystem Metric Finset NativeTransferLambda NativeTransferFive
open scoped Topology
noncomputable section

def total (z : E) := z 7 + z 8 + z 9 + z 10
def R (z : E) (i : Fin 5) := z 2 * vec5 z i.val - (total z + 1)
def K (z : E) (i : Fin 5) := (1+3*(i.val:ℝ))*vec5 z i.val + 2*total z
def H (z : E) (i : Fin 5) := vec5 z i.val + 2
def poly (z : E) (i : Fin 5) (x y : ℝ) :=
  if i.val = 4 then -y * R z i + 2 * total z + 16
  else y*x*R z i - y*K z i - x*H z i

set_option maxHeartbeats 6000000 in
theorem split5 (z : E) (i : Fin 5) (pb : b z ≠ 0) (pc : c z ≠ 0) :
    cleared z ⟨i.val+4,by omega⟩ = poly z i (b z) (c z) := by
  have wb (k : Fin 16) (hk : 6 ≤ k.val) : w z k =
      if (triple k).2.1 = 4 then c z else b z := by
    fin_cases k <;> norm_num at hk <;>
      norm_num [w,budget,NativeTransferBudget.slope,triple,b,c] <;> ring
  unfold w at wb
  have e : Real.sqrt 3*z 0-z 1-1 = -(b z) := by unfold b; ring
  have ec : 1+z 0+z 1 = c z := rfl
  fin_cases i <;> (
    norm_num [cleared,NativeTransferSystem.residual,form,line,NativeTransferSystem.unit,
      triple,Fin.sum_univ_succ,sum_range_succ,wb,denominator,e,ec,poly,R,K,H,total,vec5]
    field_simp
    all_goals ring)

def db (j : I) := axis j 1 - Real.sqrt 3 * axis j 0
def D (z : E) (i : Fin 5) (j : I) :=
  if i.val = 4 then -R z i else (b z + c z*db j)*R z i - K z i - db j*H z i

theorem diff5ab (z : E) (hz : z ∈ closedBall center radius) (i : Fin 5) (j : I)
    (hj : j.val < 2) : jac z ⟨i.val+4,by omega⟩ j = D z i j := by
  obtain ⟨_,h,hc⟩ := scales z hz
  have pc : 0 < c z := by unfold c; linarith
  have pb : 0 < b z := by
    by_contra! e
    have t := mul_nonpos_of_nonneg_of_nonpos pc.le e
    unfold b c at t
    linarith
  let x := fun t : ℝ => b z + t * db j
  let y := fun t : ℝ => c z + t
  have dx : HasDerivAt x (db j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (db j)).const_add (b z))
  have dy : HasDerivAt y 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (c z)
  have d : HasDerivAt (fun t => poly z i (x t) (y t)) (D z i j) 0 := by
    unfold poly D
    split_ifs
    · simpa using (((dy.neg.mul_const (R z i)).add_const (2*total z)).add_const 16)
    · have g := ((((dy.mul dx).mul_const (R z i)).sub (dy.mul_const (K z i))).sub
        (dx.mul_const (H z i)))
      simpa [x,y,mul_comm (db j)] using! g
  apply (along z hz _ j).unique
  apply d.congr_of_eventuallyEq
  filter_upwards [dx.continuousAt.eventually_ne (show x 0 ≠ 0 by simpa [x] using pb.ne'),
    dy.continuousAt.eventually_ne (show y 0 ≠ 0 by simpa [y] using pc.ne')] with t ht hu
  have ex : b (shift z j t) = x t := by simp [x,shift,b,db]; ring
  have ey : c (shift z j t) = y t := by
    have a : j = 0 ∨ j = 1 := by
      rw [Fin.ext_iff,Fin.ext_iff]; change j.val = 0 ∨ j.val = 1; omega
    rcases a with rfl | rfl <;> norm_num [y,c,shift,axis] <;> ring
  have e (k : I) (hk : 2 ≤ k.val) : shift z j t k = z k := by
    simp [shift,axis,show k ≠ j by intro he; rw [he] at hk; omega]
  have v : vec5 (shift z j t) = vec5 z := by
    funext n
    unfold vec5
    split
    · exact e ⟨7+n,by omega⟩ (by simp; omega)
    · rfl
  rw [split5 _ i (by rw [ex]; exact ht) (by rw [ey]; exact hu),ex,ey]
  simp only [poly,R,K,H,total,v,e 2 (by decide),e 7 (by decide),e 8 (by decide),
    e 9 (by decide),e 10 (by decide)]

theorem coords5 (z : E) (hz : z ∈ closedBall center radius) :
    (0.543536890 ≤ z 7 ∧ z 7 ≤ 0.543536891) ∧
    (0.632599365 ≤ z 8 ∧ z 8 ≤ 0.632599366) ∧
    (0.756568642 ≤ z 9 ∧ z 9 ≤ 0.756568643) ∧
    (0.940968405 ≤ z 10 ∧ z 10 ≤ 0.940968406) := by
  have h (i : I) := (norm_le_pi_norm (z-center) i).trans
    (show ‖z-center‖ ≤ radius by rw [← dist_eq_norm]; exact hz)
  have u := h 7
  have v := h 8
  have w := h 9
  have x := h 10
  norm_num [Pi.sub_apply,Real.norm_eq_abs,abs_le,center,radius] at u v w x
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

set_option maxHeartbeats 7000000 in
theorem bounds (z : E) (hz : z ∈ closedBall center radius) (i : Fin 5) (j : Fin 2) :
    |jac z ⟨i.val+4,by omega⟩ ⟨j.val,by omega⟩ -
      J ⟨i.val+4,by omega⟩ ⟨j.val,by omega⟩| ≤ 1/5000 := by
  rw [diff5ab z hz i _ j.isLt]
  obtain ⟨x,y,l⟩ := tight z hz
  obtain ⟨u,v,w,m⟩ := coords5 z hz
  have s : 1.732050807 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732050808 := by
    constructor <;> linarith [NativeTransferCenter.sqrt_bounds]
  have t : 2.873673302 ≤ total z ∧ total z ≤ 2.873673306 := by
    unfold total; constructor <;> linarith
  have sx := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s x
  have hb : 1.052541787 ≤ b z ∧ b z ≤ 1.052541795 := by unfold b; constructor <;> linarith
  have hc : 1.197792461 ≤ c z ∧ c z ≤ 1.197792463 := by unfold c; constructor <;> linarith
  have cs := prod _ _ _ _ _ _ (by norm_num) (by norm_num) hc s
  have d0 : 1.022095600 ≤ c z * Real.sqrt 3 - b z ∧
      c z * Real.sqrt 3 - b z ≤ 1.022095622 := by constructor <;> linarith
  have d1 : 2.250334248 ≤ b z+c z ∧ b z+c z ≤ 2.250334258 := by constructor <;> linarith
  fin_cases i
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l u
    have hr : 8100368/1000000 ≤ R z 0 ∧ R z 0 ≤ 8100371/1000000 := by
      norm_num [R,vec5]; constructor <;> linarith only [p,t]
    have e := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d0 hr
    have f := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d1 hr
    have g := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s u
    fin_cases j <;> norm_num [D,db,axis,K,H,vec5,J,V,abs_le] <;>
      constructor <;> linarith only [e,f,g,s,t,u]
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l v
    have hr : 10062402/1000000 ≤ R z 1 ∧ R z 1 ≤ 10062405/1000000 := by
      norm_num [R,vec5]; constructor <;> linarith only [p,t]
    have e := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d0 hr
    have f := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d1 hr
    have g := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s v
    fin_cases j <;> norm_num [D,db,axis,K,H,vec5,J,V,abs_le] <;>
      constructor <;> linarith only [e,f,g,s,t,v]
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l w
    have hr : 12793428/1000000 ≤ R z 2 ∧ R z 2 ≤ 12793431/1000000 := by
      norm_num [R,vec5]; constructor <;> linarith only [p,t]
    have e := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d0 hr
    have f := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d1 hr
    have g := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s w
    fin_cases j <;> norm_num [D,db,axis,K,H,vec5,J,V,abs_le] <;>
      constructor <;> linarith only [e,f,g,s,t,w]
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l m
    have hr : 16855730/1000000 ≤ R z 3 ∧ R z 3 ≤ 16855733/1000000 := by
      norm_num [R,vec5]; constructor <;> linarith only [p,t]
    have e := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d0 hr
    have f := prod _ _ _ _ _ _ (by norm_num) (by norm_num) d1 hr
    have g := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s m
    fin_cases j <;> norm_num [D,db,axis,K,H,vec5,J,V,abs_le] <;>
      constructor <;> linarith only [e,f,g,s,t,m]
  · fin_cases j <;> norm_num [D,R,vec5,J,V,abs_le] <;>
      constructor <;> linarith only [l,t]

theorem count :
    (Finset.univ.filter (fun p : I × I => 9 ≤ p.1.val ∧ p.2 ≠ 2)).card = 20 := by
  decide +kernel

theorem remaining (near : ∀ z ∈ closedBall center radius, ∀ i j : I,
    9 ≤ i.val → j ≠ 2 → |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferFirst.remaining
  intro z hz i j hi t e _
  by_cases h : 9 ≤ i.val
  · exact near z hz i j h e
  have r := bounds z hz ⟨i.val-4,by omega⟩ ⟨j.val,by omega⟩
  simpa only [Nat.sub_add_cancel hi,Fin.eta] using r

#print axioms count
#print axioms remaining
#print axioms bounds
#print axioms diff5ab
#print axioms split5
end
end NativeTransferSecond
