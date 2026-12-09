/- GID: D5/S3/Geometry/AngularReadouts/SignedMatchingCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedMatchingCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A signed matching sum with opposite nonzero coefficients vanishes at a strictly positive integer array of bounded height. The construction crosses at a single column and uses its homogeneity to clear denominators. -/
import D5.S3.Geometry.AngularReadouts.SignedMatchingIsolation

namespace D5.S3.Geometry.AngularReadouts.SignedMatchingCancellation
open SignedMatchingIsolation Finset
set_option autoImplicit false

def witnessBound (n : ℕ) := 2 * budget n * height n

private def splice {n : ℕ} (A B : Weights n) (t : ℕ) : Weights n :=
  fun i j => if j.val<t then B i j else A i j

private def mix {n : ℕ} (A B : Weights n) (j : Fin n) (x y : ℤ) : Weights n :=
  fun i k => if k=j then x*A i k+y*B i k else A i k

private theorem mix_eval {n : ℕ} (c : Perm n → ℤ) (A B : Weights n) (j : Fin n) (x y : ℤ)
    (agree : ∀ i k, k≠j → A i k=B i k) :
    eval c (mix A B j x y)=x*eval c A+y*eval c B := by
  classical
  unfold eval
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have rest (k) (hk : k∈univ.erase j) : mix A B j x y (p k) k=A (p k) k := by
    simp [mix,(Finset.mem_erase.mp hk).1]
  have equal (k) (hk : k∈univ.erase j) : B (p k) k=A (p k) k :=
    (agree _ _ (Finset.mem_erase.mp hk).1).symm
  unfold monomial
  rw [←Finset.mul_prod_erase univ (fun k => mix A B j x y (p k) k) (mem_univ j),
    ←Finset.mul_prod_erase univ (fun k => A (p k) k) (mem_univ j),
    ←Finset.mul_prod_erase univ (fun k => B (p k) k) (mem_univ j)]
  rw [Finset.prod_congr rfl rest,Finset.prod_congr rfl equal]
  simp only [mix,ite_true]
  ring

theorem bounded_zero {n : ℕ} (c : Perm n → ℤ) (hc : ∀ p, |c p|≤1) (p q : Perm n)
    (plus : c p=1) (minus : c q= -1) :
    ∃ w : Weights n, Box (witnessBound n) w ∧ eval c w=0 := by
  let walk := splice (peak p) (peak q)
  let f (t : ℕ) := eval c (walk t)
  have box (t : ℕ) : Box (height n) (walk t) := by
    intro i j
    dsimp [walk,splice]; split
    · exact peak_box q i j
    · exact peak_box p i j
  have start : 0<f 0 := by
    have first : walk 0=peak p := by funext i j; simp [walk,splice]
    simpa [f,first] using (isolation c hc p).1 plus
  have finish : f n<0 := by
    have last : walk n=peak q := by funext i j; simp [walk,splice,j.isLt]
    simpa [f,last] using (isolation c hc q).2 minus
  have cross (t : ℕ) (ht : t≤n) (neg : f t≤0) : ∃ k, k<n ∧ 0<f k ∧ f (k+1)≤0 := by
    induction t with
    | zero => omega
    | succ k ih =>
      by_cases h : 0<f k
      · exact ⟨k,by omega,h,neg⟩
      · exact ih (by omega) (by omega)
  obtain ⟨k,hk,lo,hi⟩ := cross n le_rfl finish.le
  let A := walk k
  let B := walk (k+1)
  let j : Fin n := ⟨k,hk⟩
  let x := -f (k+1)
  let y := f k
  have xp : 0 ≤ x := neg_nonneg.mpr hi
  have yp : 0 < y := lo
  have xb : x ≤ budget n := by
    have h : -budget n ≤ f (k+1) := (abs_le.mp (eval_bound c hc (box (k+1)))).1
    change -f (k+1) ≤ _; omega
  have yb : y ≤ budget n := (abs_le.mp (eval_bound c hc (box k))).2
  have agree (i t : Fin n) (ht : t≠j) : A i t=B i t := by
    have neq : t.val≠k := fun h => ht (Fin.ext h)
    have eq : (t.val<k) ↔ t.val<k+1 := by omega
    simp [A,B,walk,splice,eq]
  refine ⟨mix A B j x y,?_,?_⟩
  · intro i t
    obtain ⟨ap,ab⟩ := box k i t
    obtain ⟨bp,bb⟩ := box (k+1) i t
    by_cases hit : t=j
    · subst t
      simp only [mix,ite_true,A,B]
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg xp ap.le) (mul_pos yp bp),?_⟩
      have left := mul_le_mul xb ab ap.le (by omega : 0≤budget n)
      have right := mul_le_mul yb bb bp.le (by omega : 0≤budget n)
      unfold witnessBound
      nlinarith
    · simp only [mix,hit,ite_false,A]
      refine ⟨ap,ab.trans ?_⟩
      have budget_pos : 1 ≤ budget n := by omega
      calc
        height n = 1 * height n := by ring
        _ ≤ (2*budget n)*height n := mul_le_mul_of_nonneg_right (by omega) (height_pos n).le
  · rw [mix_eval c A B j x y agree]
    change -f (k+1)*f k + f k*f (k+1)=0
    ring

end D5.S3.Geometry.AngularReadouts.SignedMatchingCancellation
