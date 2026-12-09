/- GID: D5/S3/Geometry/AngularReadouts/NegativeClosedWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NegativeClosedWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every closed directed walk with negative product contains a simple negative cycle. A parity-changing path in the signed double cover is equivalent to such a walk. -/
import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace D5.S3.Geometry.AngularReadouts.NegativeClosedWalk
set_option autoImplicit false
variable {α : Type*}

def gain (g : α → α → ℤ) : List α → α → ℤ
  | [],_ => 1
  | x::xs,z => g x (xs.headD z) * gain g xs z

def Closed (g : α → α → ℤ) (l : List α) (z : α) := l.headD z=z ∧ gain g l z<0

private theorem head_append (l r : List α) (z : α) :
    (l++r).headD z=l.headD (r.headD z) := by cases l <;> rfl

theorem gain_append (g : α → α → ℤ) (l r : List α) (z : α) :
    gain g (l++r) z=gain g l (r.headD z)*gain g r z := by
  induction l with
  | nil => simp [gain]
  | cons x xs ih => simp [gain,ih,mul_assoc]

private theorem repeat_split {l : List α} (h : ¬l.Nodup) :
    ∃ a b c x, l=a++x::(b++x::c) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x∈l
    · obtain ⟨b,c,rfl⟩ := List.append_of_mem hx
      exact ⟨[],b,c,x,rfl⟩
    · obtain ⟨a,b,c,y,eq⟩ := ih (fun nd => h (List.nodup_cons.mpr ⟨hx,nd⟩))
      exact ⟨x::a,b,c,y,congrArg (x::·) eq⟩

theorem simple {g : α → α → ℤ} {l : List α} {z : α} (h : Closed g l z) :
    ∃ t y, Closed g t y ∧ t.Nodup := by
  by_cases nd : l.Nodup
  · exact ⟨l,z,h,nd⟩
  obtain ⟨a,b,c,x,rfl⟩ := repeat_split nd
  let loop := x::b
  let tail := x::c
  have start : (a++tail).headD z=z := by simpa [head_append,tail] using h.1
  have split : gain g (a++x::(b++x::c)) z=gain g loop x * gain g (a++tail) z := by
    change gain g (a++(loop++tail)) z=_
    rw [gain_append,gain_append g loop tail,gain_append g a tail]
    change gain g a x * (gain g loop x * gain g tail z) = gain g loop x * (gain g a x * gain g tail z)
    ring
  have neg := h.2
  rw [split] at neg
  by_cases left : gain g loop x<0
  · have smaller : loop.length < (a++x::(b++x::c)).length := by simp [loop]; omega
    exact simple (l:=loop) (z:=x) ⟨rfl,left⟩
  · have smaller : (a++tail).length < (a++x::(b++x::c)).length := by simp [tail]
    exact simple (l:=a++tail) (z:=z) ⟨start,lt_of_not_ge (fun right => neg.not_ge (mul_nonneg (le_of_not_gt left) right))⟩
termination_by l.length

/-- The Boolean coordinate records whether the product so far is negative. -/
def Lift (g : α → α → ℤ) (u v : α × Bool) :=
  g u.1 v.1 ≠ 0 ∧ v.2 = (u.2 ^^ decide (g u.1 v.1<0))

private def changeSign (s : Bool) (v : ℤ) := s ^^ decide (v<0)

private theorem change_mul (b : Bool) {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    changeSign b (x*y)=changeSign (changeSign b x) y := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k <;>
    cases b <;> simp [changeSign,mul_neg_iff,h,k,h.not_gt,k.not_gt]

private theorem lift_path (g : α → α → ℤ) (l : List α) (z : α) (s : Bool) (nz : gain g l z≠0) :
    Relation.ReflTransGen (Lift g) (l.headD z,s) (z,changeSign s (gain g l z)) := by
  induction l generalizing s with
  | nil => simpa [gain,changeSign] using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Lift g) (z,s) (z,s))
  | cons x xs ih =>
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    rw [gain,change_mul s a b]
    exact (ih (changeSign s (g x (xs.headD z))) b).head (show Lift g (x,s) (xs.headD z,_) from ⟨a,rfl⟩)

private theorem from_lift (g : α → α → ℤ) {u v : α × Bool} (h : Relation.ReflTransGen (Lift g) u v) :
    ∃ l : List α, l.headD v.1=u.1 ∧ gain g l v.1≠0 ∧ v.2=changeSign u.2 (gain g l v.1) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl,by simp [gain],by simp [gain,changeSign]⟩
  | head edge _ ih =>
    obtain ⟨l,start,nz,sign⟩ := ih
    obtain ⟨val,step⟩ := edge
    refine ⟨_::l,rfl,?_,?_⟩
    · exact mul_ne_zero (start ▸ val) nz
    · simp only [gain,start,change_mul _ val nz]
      simpa only [changeSign,step] using sign

theorem lift_iff (g : α → α → ℤ) (x : α) :
    Relation.ReflTransGen (Lift g) (x,false) (x,true) ↔ ∃ l, Closed g l x := by
  constructor
  · intro h
    obtain ⟨l,start,_,neg⟩ := from_lift g h
    exact ⟨l,start,by simpa [changeSign,eq_comm] using neg⟩
  · rintro ⟨l,start,neg⟩
    have r := lift_path g l x false (ne_of_lt neg)
    rw [start] at r
    simpa [changeSign,neg] using r

end D5.S3.Geometry.AngularReadouts.NegativeClosedWalk
