import NativePrimeDrift
import NativeHopfStability
import Mathlib.Analysis.Quaternion
namespace NativeHopfRatio
open Quaternion NativeHopfRigidity NativePrimeDrift NativeWords Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def view (v w p : Q) := (H p v,H p w)
def ratio (v w p q : Q) : ℝ := 1 + dist (view v w p) (view v w q)

theorem kernel (v w p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (hv : star v = -v) (hvw : v*w ≠ w*v) :
    ratio v w p q = 1 ↔ q = p ∨ q = -p := by
  rw [← pair hp hq hv hvw]
  simp [ratio,view]

theorem triangle (v w p q r : Q) :
    ratio v w p r ≤ ratio v w p q * ratio v w q r := by
  unfold ratio
  linarith [dist_triangle (view v w p) (view v w q) (view v w r),
    mul_nonneg (dist_nonneg : 0 ≤ dist (view v w p) (view v w q))
      (dist_nonneg : 0 ≤ dist (view v w q) (view v w r))]

theorem unitH {p v : Q} (hp : normSq p = 1) (hv : normSq v = 1) :
    ‖H p v‖ = 1 := by
  have e : normSq (H p v) = 1 := by rw [H,map_mul,map_mul,normSq_star,hp,hv,one_mul,one_mul]
  rw [normSq_eq_norm_mul_self] at e
  nlinarith [norm_nonneg (H p v)]

theorem bound (v w p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (hv : normSq v = 1) (hw : normSq w = 1) : ratio v w p q ≤ 3 := by
  have a (u : Q) (hu : normSq u = 1) : dist (H p u) (H q u) ≤ 2 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [unitH hp hu,unitH hq hu]; norm_num)
  rw [ratio,view,view,Prod.dist_eq]
  linarith [max_le (a v hv) (a w hw)]

theorem simultaneous (v w : Q) (p : ℕ → Q) (n : ℕ) (E : ℝ) (he : 0 < E) :
    fits n E (fun i j => ratio v w (p i) (p j)) ↔
    ∀ i ≥ n, ∀ j ≥ n, squareError i^2-E ≤ ratio v w (p i) (p j)*(squareError j^2+E) :=
  pairs n E _ he (fun _ _ => le_add_of_nonneg_right dist_nonneg)
    (fun _ => by simp [ratio]) (fun _ _ _ => triangle _ _ _ _ _)

theorem hopfRH (v w : Q) (p : ℕ → Q) (hp : ∀ i, normSq (p i) = 1)
    (hv : normSq v = 1) (hw : normSq w = 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, fits n ((C*windowRate n)^2)
      (fun i j => ratio v w (p i) (p j))) ↔ RiemannHypothesis :=
  boundedRH _ 3 (fun _ _ => le_add_of_nonneg_right dist_nonneg)
    (fun i j => bound v w _ _ (hp i) (hp j) hv hw)


theorem resolve (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (c s : ℝ) (hs : s^2 ≤ c^2) :
    4*s^2*NativeHopfStability.drift p q ≤
      (ratio (NativeHopfStability.axis c s) (NativeHopfStability.axis c (-s)) p q - 1)^2 := by
  let v := NativeHopfStability.axis c s
  let w := NativeHopfStability.axis c (-s)
  let d := dist (view v w p) (view v w q)
  have aux (u : Q) (h : dist (H p u) (H q u) ≤ d) :
      NativeHopfStability.loss p q u ≤ d^2 := by
    rw [dist_comm,dist_eq_norm] at h
    rw [NativeHopfStability.loss,normSq_eq_norm_mul_self,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have a := aux v (by unfold d view; rw [Prod.dist_eq]; exact le_max_left _ _)
  have b := aux w (by unfold d view; rw [Prod.dist_eq]; exact le_max_right _ _)
  have l := NativeHopfStability.lower hp hq hs
  change 8*s^2*NativeHopfStability.drift p q ≤
    NativeHopfStability.loss p q v + NativeHopfStability.loss p q w at l
  change 4*s^2*NativeHopfStability.drift p q ≤ (1+d-1)^2
  rw [add_sub_cancel_left]
  linarith

#print axioms resolve
#print axioms kernel
#print axioms simultaneous
#print axioms hopfRH
end
end NativeHopfRatio
