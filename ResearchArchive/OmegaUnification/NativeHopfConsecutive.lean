import NativeHopfOrbit
namespace NativeHopfConsecutive
open NativeHopfOrbit NativeHopfQuadrature Real
noncomputable section

def invPoint (u : ℝ × ℝ) := (u.1,-u.2)

theorem neg (x : ℝ) : invPoint (point x) = point (-x) := by
  simp [point,coordinates _ _ (map_one _),invPoint,mul_neg,neg_div]

def peel : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ
  | 0,u,_ => u
  | m+1,u,v => peel m (mul u (invPoint v)) v

theorem remove (m : ℕ) (x e : ℝ) :
    peel m (point (x+m*e)) (point e) = point x := by
  induction m with
  | zero => simp [peel]
  | succ m ih =>
    rw [peel,neg,add,Nat.cast_succ,show x+(m+1:ℝ)*e + -e = x+m*e by ring,ih]

def read (m : ℕ) (x e : ℝ) := (point (x+m*e),point (x+(m+1:ℝ)*e))

def decode (m : ℕ) (w : (ℝ × ℝ) × (ℝ × ℝ)) :=
  let v := mul w.2 (invPoint w.1)
  (peel m w.1 v,v)

theorem recover (m : ℕ) (x e : ℝ) :
    decode m (read m x e) = (point x,point e) := by
  have h : mul (point (x+(m+1:ℝ)*e)) (invPoint (point (x+m*e))) = point e := by
    rw [neg,add,show x+(m+1:ℝ)*e + -(x+m*e) = e by ring]
  simp only [decode,read,h,remove]

theorem fibers (m : ℕ) (x e y r : ℝ) :
    read m x e = read m y r ↔
      (∃ k : ℤ, x = y+256*k) ∧ (∃ l : ℤ, e = r+256*l) := by
  constructor
  · intro t
    have h := congrArg (decode m) t
    rw [recover,recover,Prod.mk.injEq,same,same] at h
    exact h
  · rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
    rw [read,read,Prod.mk.injEq,same,same]
    refine ⟨⟨k+m*l,?_⟩,⟨k+(m+1)*l,?_⟩⟩ <;> rw [hk,hl] <;> push_cast <;> ring

#print axioms recover
#print axioms fibers
end
end NativeHopfConsecutive
