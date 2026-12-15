import NativeSlotHopfLoop
namespace NativeSlotHorizontal
open NativeSlotLocalGap NativeSlotPath NativeSlotHolonomy NativeSlotHopfLoop
noncomputable section
def J (x : H) : H := ⟨-x.b,x.a,x.d,-x.c⟩
def span2 (x : H) (s t : ℝ) : H :=
  ⟨s*x.a-t*x.b,s*x.b+t*x.a,s*x.c+t*x.d,s*x.d-t*x.c⟩

def plane (p : ℝ × ℝ × ℝ) (v : H) : H :=
  let (a,b,c) := p
  ⟨((1+a)*v.a-c*v.c+b*v.d)/2,
   ((1+a)*v.b+b*v.c+c*v.d)/2,
   (-c*v.a+b*v.b+(1-a)*v.c)/2,
   (b*v.a+c*v.b+(1-a)*v.d)/2⟩

theorem project (x v : H) (h : dot x x = 1) :
    plane (hopf x) v = span2 x (dot x v) (dot (J x) v) := by
  unfold dot at h
  unfold plane hopf span2 J dot
  dsimp
  congr 1 <;> rw [← h] <;> ring

def chain (p : ℕ → ℝ × ℝ × ℝ) : ℕ → H → H
  | 0 => plane (p 0)
  | n+1 => fun v => plane (p (n+1)) (chain p n v)

theorem step (x y : H) (h : dot y y = 1) (e : dot (J y) x = 0) (s t : ℝ) :
    plane (hopf y) (span2 x s t) = span2 y (dot y x*s) (dot y x*t) := by
  rw [project _ _ h]
  have a : dot y (span2 x s t) = dot y x*s - dot (J y) x*t := by
    unfold dot span2 J
    ring
  have b : dot (J y) (span2 x s t) = dot (J y) x*s + dot y x*t := by
    unfold dot span2 J
    ring
  rw [a,b,e,zero_mul,zero_mul,sub_zero,zero_add]

theorem product (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (n : ℕ) (e : ∀ k < n, dot (J (x (k+1))) (x k) = 0) (v : H) :
    chain (hopf ∘ x) n v = span2 (x n) (gain x n*dot (x 0) v)
      (gain x n*dot (J (x 0)) v) := by
  induction n with
  | zero => simp [chain,gain,project _ _ (h 0)]
  | succ n ih =>
    simp only [chain,Function.comp_apply]
    rw [ih (fun k l => e k (by omega)),step _ _ (h _) (e n (by omega))]
    unfold gain
    rw [Finset.prod_range_succ]
    congr 1 <;> ring

def decode (p : ℕ → ℝ × ℝ × ℝ) (n : ℕ) :=
  ((chain p n ⟨1,0,0,0⟩).a + (chain p n ⟨0,1,0,0⟩).b +
   (chain p n ⟨0,0,1,0⟩).c + (chain p n ⟨0,0,0,1⟩).d)/2

theorem recover (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (n : ℕ) (e : ∀ k < n, dot (J (x (k+1))) (x k) = 0) :
    decode (hopf ∘ x) n = loopGain x n := by
  simp only [decode,product x h n e,span2,J,dot,loopGain]
  ring

theorem channels (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (n : ℕ) (e : ∀ k < n, dot (J (x (k+1))) (x k) = 0)
    (z : H) (i j : Fin 8) :
    NativeSlotCrossFrame.applyP (x 0) (path x z n) i j =
      decode (hopf ∘ x) n * NativeSlotFrame.read (x 0) z i j := by
  rw [recover x h n e]
  exact returnRead x h z n i j

#print axioms channels
#print axioms recover
end
end NativeSlotHorizontal
