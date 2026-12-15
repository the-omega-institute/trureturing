import NativeSlotMatchedWeights
namespace NativeSlotWeightedLift
open NativeSlotCollision NativeSlotRawCollision NativeSlotOrthogonal NativeSlotWeightedOrder NativeSlotMatchedWeights
noncomputable section

def k (w : Samples) : V := fun i => w.left i*w.right i/(w.left i+w.right i)
def mass (w : Samples) := w.center + 4*∑ i, k w i
def c (w : Samples) (t : ℝ) (z : V) := -(2*∑ i, k w i*(t*z i))/mass w
def rep (w : Samples) (t : ℝ) (z : V) : Samples :=
  ⟨c w t z,fun i => w.right i*(2*c w t z+t*z i)/(w.left i+w.right i),
    fun i => w.left i*(2*c w t z+t*z i)/(w.left i+w.right i)⟩

variable (w : Samples) (hc : 0 < w.center) (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i)
include hl hr

theorem reads (t : ℝ) (ht : 0 < t) (z : V) : observe t (rep w t z) = z := by
  funext i
  simp only [observe,rep]
  field_simp [(add_pos (hl i) (hr i)).ne',ht.ne']
  ring

include hc
theorem zeroAvg (t : ℝ) (z : V) : avg w (rep w t z) = 0 := by
  have hm : 0 < mass w := by
    unfold mass
    have a : 0 ≤ ∑ i, k w i := Finset.sum_nonneg fun i _ =>
      (div_pos (mul_pos (hl i) (hr i)) (add_pos (hl i) (hr i))).le
    linarith
  have a (i) : w.left i*(rep w t z).left i+w.right i*(rep w t z).right i =
      4*c w t z*k w i+2*(k w i*(t*z i)) := by
    simp only [rep,k]
    ring
  rw [avg]
  simp_rw [a]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change w.center*c w t z + _ = _
  have e : c w t z * mass w = -(2*∑ i, k w i*(t*z i)) := div_mul_cancel₀ _ hm.ne'
  unfold mass at e
  linarith

theorem gap (t : ℝ) (z : V) (b : ℝ) (v : V) :
    let x := rep w t z
    dotW w (shift x b v) (shift x b v) = dotW w x x + w.center*b^2 +
      ∑ i, (w.left i*(b+v i)^2+w.right i*(b-v i)^2) := by
  let x := rep w t z
  have bal (i) : w.left i*x.left i = w.right i*x.right i := by
    simp only [x,rep]
    ring
  have a (i) : w.left i*(x.left i+b+v i)*(x.left i+b+v i) +
      w.right i*(x.right i+b-v i)*(x.right i+b-v i) =
      (w.left i*x.left i*x.left i+w.right i*x.right i*x.right i) +
      2*b*(w.left i*x.left i+w.right i*x.right i) +
      (w.left i*(b+v i)^2+w.right i*(b-v i)^2) := by
    linarith only [congrArg (fun u : ℝ => 2*v i*u) (bal i)]
  have e : avg w x = 0 := zeroAvg w hc hl hr t z
  unfold avg at e
  rw [Finset.sum_add_distrib] at e
  change dotW w (shift x b v) (shift x b v) = dotW w x x + _ + _
  simp only [dotW,shift,a,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [congrArg (fun u : ℝ => 2*b*u) e]

theorem minimum (t : ℝ) (ht : 0 < t) (z : V) (y : Samples) (hy : observe t y = z) :
    let x := rep w t z
    dotW w x x ≤ dotW w y y ∧ (dotW w x x = dotW w y y ↔ y = x) := by
  obtain ⟨b,v,rfl⟩ := (fiber t ht (rep w t z) y).mp ((reads w hl hr t ht z).trans hy.symm)
  let f := fun i => w.left i*(b+v i)^2+w.right i*(b-v i)^2
  have hf (i) : 0 ≤ f i := add_nonneg (mul_nonneg (hl i).le (sq_nonneg _))
    (mul_nonneg (hr i).le (sq_nonneg _))
  have hs : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
  have hb := mul_nonneg hc.le (sq_nonneg b)
  have e := gap w hc hl hr t z b v
  dsimp only at e ⊢
  unfold f at hs
  refine ⟨by linarith,?_,fun a => by rw [a]⟩
  intro l
  have bz : b = 0 := by
    by_contra h
    linarith [mul_pos hc (sq_pos_of_ne_zero h)]
  have vz (i) : v i = 0 := by
    have a := Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)
    unfold f at a
    by_contra h
    have d : b+v i ≠ 0 := by simpa [bz] using h
    linarith [mul_pos (hl i) (sq_pos_of_ne_zero d),mul_nonneg (hr i).le (sq_nonneg (b-v i))]
  simp [shift,bz,vz]

#print axioms minimum
#print axioms reads
#print axioms gap
end
end NativeSlotWeightedLift
