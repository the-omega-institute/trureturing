/- GID: D5/S3/Geometry/AngularReadouts/UnitBicliqueWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitBicliqueWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With unit differences modulo nine every valid complete bipartite assignment is constant on at least one side. Summing three products yields its weighted partition polynomial with a linear number of arithmetic operations. -/
import D5.S3.Geometry.AngularReadouts.UnitStarEdges

namespace D5.S3.Geometry.AngularReadouts.UnitBicliqueWeights
open UnitStarEdges
set_option autoImplicit false
abbrev Z := Fin 9
variable {A B R : Type} [Fintype A] [Fintype B] [CommRing R]

private theorem symm_adj : ∀ a b : Z, Adj a b ↔ Adj b a := by decide
private theorem rectangle : ∀ a b x y : Z,
    Adj a x → Adj a y → Adj b x → Adj b y → a=b ∨ x=y := by decide

omit [Fintype A] [Fintype B] in
theorem one_side (i : A) (j : B) (a : A → Z) (b : B → Z) (h : ∀ l r, Adj (a l) (b r)) :
    a=(fun _ => a i) ∨ b=(fun _ => b j) := by
  by_cases left : ∀ l, a l=a i
  · exact Or.inl (funext left)
  · obtain ⟨l,ne⟩ := not_forall.mp left
    exact Or.inr (funext (fun r => (rectangle _ _ _ _ (h l r) (h l j) (h i r) (h i j)).resolve_left ne))

private def mono {I : Type} [Fintype I] (w : I → Z → R) (c : I → Z) := ∏ i, w i (c i)
private def fixed {I : Type} [Fintype I] (w : I → Z → R) (x : Z) := ∏ i, w i x
private def near {I : Type} [Fintype I] (w : I → Z → R) (x : Z) := ∏ i, (w i (x+1) + w i (x-1))

private theorem near_sum {I : Type} [Fintype I] [DecidableEq I] (w : I → Z → R) (x : Z) :
    near w x = ∑ c : I → Z, if ∀ i, Adj x (c i) then mono w c else 0 := by
  classical
  have twice : ∀ y : Z, y+1≠y-1 := by decide
  have per (i : I) : w i (x+1) + w i (x-1) = ∑ y : Z, if Adj x y then w i y else 0 := by
    have point (y : Z) : (if Adj x y then w i y else 0) =
        (if y=x+1 then w i y else 0) + (if y=x-1 then w i y else 0) := by
      by_cases a : y=x+1 <;> by_cases b : y=x-1
      · exact False.elim (twice x (a.symm.trans b))
      · simp [Adj,a,twice x]
      · simp [Adj,b,Ne.symm (twice x)]
      · simp [Adj,a,b]
    simp only [point,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [near,per,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : ∀ i, Adj x (c i)
  · simp [h,mono]
  · obtain ⟨i,bad⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bad])

private theorem left_sum (i : A) [DecidableEq A] [DecidableEq B] (w : A → Z → R) (v : B → Z → R) :
    (∑ x : Z, fixed w x * near v x) = ∑ a : A → Z, ∑ b : B → Z,
      if a=(fun _ => a i) ∧ (∀ r, Adj (a i) (b r)) then mono w a * mono v b else 0 := by
  classical
  have select (x : Z) : fixed w x * near v x =
      ∑ a : A → Z, if a=(fun _ => x) then mono w a * near v x else 0 := by simp [fixed,mono]
  simp only [select]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a=(fun _ => a i)
  · have test (x : Z) : a=(fun _ => x) ↔ a i=x :=
      ⟨fun eq => congrFun eq i,fun eq => h.trans (congrArg (fun t => fun _ : A => t) eq)⟩
    simp only [test,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [true_and,near_sum,Finset.mul_sum,mul_ite,mul_zero]
  · have test (x : Z) : ¬ a=(fun _ => x) := fun eq => h (by rw [eq])
    simp [test]

private theorem swap_pairs {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_congr rfl
      (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem both_sum (i : A) (j : B) [DecidableEq A] [DecidableEq B]
    (w : A → Z → R) (v : B → Z → R) :
    (∑ x : Z, ∑ y : Z, if Adj x y then fixed w x * fixed v y else 0) =
      ∑ a : A → Z, ∑ b : B → Z,
        if a=(fun _ => a i) ∧ b=(fun _ => b j) ∧ Adj (a i) (b j) then mono w a * mono v b else 0 := by
  classical
  have spread (x y : Z) : (if Adj x y then fixed w x * fixed v y else 0) =
      ∑ a : A → Z, ∑ b : B → Z, if a=(fun _ => x) then
        (if b=(fun _ => y) then (if Adj x y then mono w a * mono v b else 0) else 0) else 0 := by
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  simp only [spread]
  calc
    _ = ∑ a : A → Z, ∑ b : B → Z, ∑ x : Z, ∑ y : Z,
        if a=(fun _ => x) then (if b=(fun _ => y) then (if Adj x y then mono w a * mono v b else 0) else 0) else 0 := by
      exact swap_pairs (fun x y a b => if a=(fun _ => x) then
        (if b=(fun _ => y) then (if Adj x y then mono w a * mono v b else 0) else 0) else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : a=fun _ => a i <;> by_cases hb : b=fun _ => b j
      · have ta (x : Z) : a=(fun _ => x) ↔ a i=x :=
          ⟨fun eq => congrFun eq i,fun eq => ha.trans (congrArg (fun t => fun _ : A => t) eq)⟩
        have tb (y : Z) : b=(fun _ => y) ↔ b j=y :=
          ⟨fun eq => congrFun eq j,fun eq => hb.trans (congrArg (fun t => fun _ : B => t) eq)⟩
        simp only [ta,tb,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,eq_self,true_and]
      · have no (y : Z) : ¬b=fun _ => y := fun eq => hb (by rw [eq])
        simp [no]
      · have no (x : Z) : ¬a=fun _ => x := fun eq => ha (by rw [eq])
        simp [no]
      · have no (x : Z) : ¬a=fun _ => x := fun eq => ha (by rw [eq])
        simp [no]

def formula (w : A → Z → R) (v : B → Z → R) :=
  (∑ x : Z, fixed w x * near v x) + (∑ y : Z, fixed v y * near w y) -
    ∑ x : Z, ∑ y : Z, if Adj x y then fixed w x * fixed v y else 0

theorem weighted (i : A) (j : B) [DecidableEq A] [DecidableEq B] (w : A → Z → R) (v : B → Z → R) :
    formula w v = ∑ a : A → Z, ∑ b : B → Z, if ∀ l r, Adj (a l) (b r) then mono w a * mono v b else 0 := by
  classical
  rw [formula,left_sum i w v,left_sum j v w,both_sum i j w v,Finset.sum_comm (f := fun (b : B → Z) (a : A → Z) =>
    if b=(fun _ => b j) ∧ (∀ l, Adj (b j) (a l)) then mono v b * mono w a else 0)]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ok : ∀ l r, Adj (a l) (b r)
  · have right (l : A) := (symm_adj ..).mp (ok l j)
    have same := one_side i j a b ok
    have forward := ok i
    have edge := ok i j
    simp only [eq_true ok,eq_true forward,eq_true right,eq_true edge,and_true,ite_true]
    have unionWeight (p q : Prop) [Decidable p] [Decidable q] (h : p ∨ q) (x y : R) :
        (if p then x*y else 0) + (if q then y*x else 0) - (if p ∧ q then x*y else 0) = x*y := by
      by_cases hp : p <;> by_cases hq : q <;> simp_all [mul_comm]
    exact unionWeight _ _ same _ _
  · have nl : ¬(a=(fun _ => a i) ∧ ∀ r, Adj (a i) (b r)) := by
      rintro ⟨h,hv⟩; exact ok (fun l r => by simpa only [congrFun h l] using hv r)
    have nr : ¬(b=(fun _ => b j) ∧ ∀ l, Adj (b j) (a l)) := by
      rintro ⟨h,hv⟩; exact ok (fun l r => by simpa only [congrFun h r] using (symm_adj ..).mp (hv l))
    have nb : ¬(a=(fun _ => a i) ∧ b=(fun _ => b j) ∧ Adj (a i) (b j)) := by
      rintro ⟨ha,hb,hv⟩; exact ok (fun l r => by simpa only [congrFun ha l,congrFun hb r] using hv)
    simp [ok,nl,nr,nb]

theorem ones (m n : ℕ) :
    formula (fun (_ : Fin m) (_ : Z) => (1:ℤ)) (fun (_ : Fin n) _ => 1) = 9*(2^m+2^n-2) := by
  have overlap : (∑ x : Z, ((Finset.univ.filter (fun y : Z => Adj x y)).card : ℤ)) = 18 := by decide
  simp [formula,near,fixed,overlap]
  ring

end D5.S3.Geometry.AngularReadouts.UnitBicliqueWeights
