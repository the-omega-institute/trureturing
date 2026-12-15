import NativeSlotHopfComplex
namespace NativeSlotHopfIntrinsic
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotHopfDefect
open NativeSlotHopfComplex
noncomputable section

def gap (p q : Base) := Real.sqrt ((p.1-q.1)^2+(p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2)/2

def diff (p q : Base) (v : H) : H :=
  let x := plane p v
  let y := plane q v
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

theorem scale (p q : Base) (v : H) :
    dot (diff p q v) (diff p q v) = gap p q ^ 2 * dot v v := by
  unfold gap
  rw [div_pow,Real.sq_sqrt (by positivity)]
  simp only [diff,plane,dot]
  ring

theorem localBound (a b x y : H) (ha : dot a a = 1) (hb : dot b b = 1)
    (hx : dot x x = 1) (hy : dot y y = 1) :
    ‖link a x * link x b - link a y * link y b‖ ≤ gap (hopf x) (hopf y) := by
  have e : link a x * link x b - link a y * link y b =
      link a (diff (hopf x) (hopf y) b) := by
    unfold diff
    rw [project x b hx,project y b hy]
    apply Complex.ext <;> simp [link,span2,J,dot] <;> ring
  rw [e]
  have g : 0 ≤ gap (hopf x) (hopf y) := by unfold gap; positivity
  let v := diff (hopf x) (hopf y) b
  have r : ‖link a v‖^2 +
      (a.c*v.a+a.d*v.b-a.a*v.c-a.b*v.d)^2 +
      (a.d*v.a-a.c*v.b+a.b*v.c-a.a*v.d)^2 = dot a a * dot v v := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [link,J,dot]
    ring
  rw [ha,show dot v v = _ from scale (hopf x) (hopf y) b,hb] at r
  change ‖link a v‖ ≤ _
  nlinarith [sq_nonneg (a.c*v.a+a.d*v.b-a.a*v.c-a.b*v.d),
    sq_nonneg (a.d*v.a-a.c*v.b+a.b*v.c-a.a*v.d)]

theorem short (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    ‖amp x n‖ ≤ 1 := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    unfold amp at *
    rw [Finset.prod_range_succ,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (contract _ _ (h _) (h _))).trans ih

def transfer (x : ℕ → H) (n : ℕ) (a b : H) :=
  link a (x n) * amp x n * link (x 0) b

def total (x y : ℕ → H) (n : ℕ) :=
  ∑ k ∈ Finset.range n, gap (hopf (x k)) (hopf (y k))

theorem opened (x y : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (g : ∀ k, dot (y k) (y k) = 1) (n : ℕ) (a b : H)
    (ha : dot a a = 1) (hb : dot b b = 1) :
    ‖transfer x n a b - transfer y n a b‖ ≤ total x y (n+1) := by
  induction n generalizing a with
  | zero => simpa [transfer,amp,total] using localBound a b _ _ ha hb (h 0) (g 0)
  | succ n ih =>
    let u := x (n+1)
    let v := y (n+1)
    have e : transfer x (n+1) a b - transfer y (n+1) a b =
        link a u * (transfer x n u b - transfer y n u b) +
        (link a u * link u (y n) - link a v * link v (y n)) *
          (amp y n * link (y 0) b) := by
      simp only [transfer,amp,Finset.prod_range_succ,u,v]
      ring
    rw [e,show total x y (n+1+1) = total x y (n+1) + gap (hopf u) (hopf v) from
      Finset.sum_range_succ _ _]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_left (norm_nonneg _) (contract _ _ ha (h _))).trans
        (ih u (h _))
    have r : ‖amp y n * link (y 0) b‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (contract _ _ (g _) hb)).trans (short y g n)
    exact (mul_le_of_le_one_right (norm_nonneg _) r).trans
      (localBound _ _ _ _ ha (g n) (h _) (g _))

theorem intrinsic (x y : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (g : ∀ k, dot (y k) (y k) = 1) (n : ℕ) :
    ‖recoverC (hopf ∘ x) n - recoverC (hopf ∘ y) n‖ ≤ total x y (n+1) := by
  rw [NativeSlotHopfComplex.recover x h n,NativeSlotHopfComplex.recover y g n]
  cases n with
  | zero =>
    have self (v : H) (p : dot v v = 1) : link v v = 1 := by
      apply Complex.ext
      · exact p
      · simp [link,J,dot]
        ring
    simp [amp,self _ (h 0),self _ (g 0),total,gap]
    positivity
  | succ n =>
    let u := x (n+1)
    let v := y (n+1)
    have e : amp x (n+1) * link (x 0) u - amp y (n+1) * link (y 0) v =
        (transfer x n u u - transfer y n u u) +
        (link (y 0) u * link u (y n) - link (y 0) v * link v (y n)) * amp y n := by
      simp only [transfer,amp,Finset.prod_range_succ,u,v]
      ring
    rw [e,show total x y (n+1+1) = total x y (n+1) + gap (hopf u) (hopf v) from
      Finset.sum_range_succ _ _]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (opened x y h g n u u (h _) (h _))
      ((mul_le_of_le_one_right (norm_nonneg _) (short y g n)).trans
        (localBound _ _ _ _ (g 0) (g n) (h _) (g _)))

theorem sharp :
    ∃ x y : ℕ → H, (∀ k, dot (x k) (x k) = 1) ∧ (∀ k, dot (y k) (y k) = 1) ∧
      total x y 2 = 1 ∧ ‖recoverC (hopf ∘ x) 1 - recoverC (hopf ∘ y) 1‖ = 1 := by
  let x : ℕ → H := fun _ => ⟨1,0,0,0⟩
  let y : ℕ → H := fun k => if k = 0 then x 0 else ⟨0,0,1,0⟩
  have h (k : ℕ) : dot (x k) (x k) = 1 := by simp [x,dot]
  have g (k : ℕ) : dot (y k) (y k) = 1 := by unfold y; split <;> simp [x,dot]
  refine ⟨x,y,h,g,?_,?_⟩
  · norm_num [total,Finset.sum_range_succ,gap,hopf,x,y,Real.sqrt_eq_rpow]
  · rw [NativeSlotHopfComplex.recover x h,NativeSlotHopfComplex.recover y g]
    norm_num [amp,x,y,link,J,dot,Complex.norm_def,Complex.normSq_apply]

#print axioms scale
#print axioms intrinsic
#print axioms sharp
end
end NativeSlotHopfIntrinsic
