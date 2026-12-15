import NativeSlotSymmetry
import NativeSlotGoldenProbe
import Mathlib.NumberTheory.Real.Irrational
namespace NativeSlotMinimax
open NativeSlotSymmetry NativeSlotLocalGap NativeSlotGoldenProbe
open NativeSlotRotorProbe (Q)
noncomputable section
set_option maxHeartbeats 3000000

def F (x : H) (i j : Fin 64) := |dot (gate i x) (gate j x)| / (16*dot x x)
def mix (a b : H) : H :=
  ⟨a.a+Real.sqrt 5*b.a,a.b+Real.sqrt 5*b.b,a.c+Real.sqrt 5*b.c,a.d+Real.sqrt 5*b.d⟩
def opt := mix (liftQ ⟨22,1,7,0⟩) (liftQ ⟨0,3,-1,0⟩)

theorem gateMix (i : Fin 64) (a b : H) :
    gate i (mix a b) = mix (gate i a) (gate i b) := by
  unfold gate mix mul
  congr 1 <;> ring

theorem castDot (a b : Q) : dot (liftQ a) (liftQ b) = (NativeSlotRotorProbe.dot a b : ℝ) := by
  simp [liftQ,dot,NativeSlotRotorProbe.dot]

theorem bridge (i j : Fin 64) : F opt i j = corr i j := by
  have d : 16*dot opt opt = 9344-128*Real.sqrt 5 := by
    norm_num [opt,mix,liftQ,dot]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have e (k : Fin 64) : gate k opt = mix (liftQ (u k)) (liftQ (w k)) := by
    unfold opt
    rw [gateMix,← liftGate,← liftGate]
    rfl
  unfold F
  rw [formula,expand,d,e,e]
  unfold A B
  push_cast
  rw [← castDot,← castDot,← castDot,← castDot]
  have m (a b c f : H) : dot (mix a b) (mix c f) =
      dot a c + 5*dot b f + Real.sqrt 5*(dot a f + dot b c) := by
    unfold mix dot
    linear_combination (b.a*f.a+b.b*f.b+b.c*f.c+b.d*f.d) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  rw [m]

theorem minimax :
    (∀ x : H, 0 < dot x x → ∃ i j, i ≠ j ∧ T ≤ F x i j) ∧
    0 < dot opt opt ∧ (∀ i j, i ≠ j → F opt i j ≤ T) ∧ F opt 0 18 = T := by
  refine ⟨globalBound,?_,?_,?_⟩
  · norm_num [opt,mix,liftQ,dot]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),limits.2]
  · intro i j h
    rw [bridge]
    exact exactMax.1 i j h
  rw [bridge]
  exact exactMax.2


def rat (a b c d : ℚ) : H := ⟨a,b,c,d⟩
def rational (x : H) := ∃ a b c d : ℚ, x = rat a b c d

theorem mulRat {x y : H} (h : rational x) (k : rational y) : rational (mul x y) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨e,f,g,i,rfl⟩ := k
  refine ⟨a*e-b*f-c*g-d*i,a*f+b*e+c*i-d*g,a*g-b*i+c*e+d*f,a*i+b*g-c*f+d*e,?_⟩
  simp [mul,rat]

theorem gateRat (i : Fin 64) {x : H} (h : rational x) : rational (gate i x) := by
  have r (n : ℕ) : rational (rot n) := by
    let s (m : ℕ) : ℚ := if m%2 = 0 then 1 else -1
    have e (m : ℕ) : (s m : ℝ) = sg m := by unfold s sg; split <;> norm_num
    exact ⟨1,s n,s (n/2),s (n/4),by simp [rat,rot,e]⟩
  apply mulRat (mulRat (r _) h)
  obtain ⟨a,b,c,d,k⟩ := r (i.val%8)
  exact ⟨a,-b,-c,-d,by simp [k,rat,conjH]⟩

theorem strictRat (x : H) (p : 0 < dot x x) (h : rational x) :
    ∃ i j, i ≠ j ∧ T < F x i j := by
  obtain ⟨i,j,ne,l⟩ := minimax.1 x p
  refine ⟨i,j,ne,lt_of_le_of_ne l ?_⟩
  have d {u v : H} (a : rational u) (hv : rational v) : ∃ q : ℚ, dot u v = q := by
    obtain ⟨a,b,c,d,rfl⟩ := a
    obtain ⟨e,f,g,k,rfl⟩ := hv
    exact ⟨a*e+b*f+c*g+d*k,by simp [dot,rat]⟩
  obtain ⟨m,r⟩ := d (gateRat i h) (gateRat j h)
  obtain ⟨n,s⟩ := d h h
  intro eq
  unfold F T at eq
  rw [r,s] at eq
  have irr : Irrational (Real.sqrt 5) := by norm_num
  apply irr.ne_rat (22*(|m|/(16*n))-18)
  push_cast
  linarith


open Filter
open scoped Topology

def curve (t : ℝ) : H := ⟨22,1+3*t,7-t,0⟩

theorem approach (ε : ℝ) (p : 0 < ε) :
    ∃ x : H, rational x ∧ 0 < dot x x ∧ ∀ i j, i ≠ j → F x i j < T+ε := by
  have eq : curve (Real.sqrt 5) = opt := by
    norm_num [curve,opt,mix,liftQ]
    constructor <;> ring
  have pos (t : ℝ) : 0 < dot (curve t) (curve t) := by
    unfold dot curve
    dsimp
    nlinarith [sq_nonneg (1+3*t),sq_nonneg (7-t)]
  have ev : ∀ᶠ t in 𝓝 (Real.sqrt 5), ∀ i j, i ≠ j → F (curve t) i j < T+ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ne : i = j
    · exact Eventually.of_forall (fun _ h => (h ne).elim)
    have c : Continuous (fun t => F (curve t) i j) := by
      unfold F
      apply Continuous.div
      · unfold dot gate mul curve
        dsimp
        fun_prop
      · unfold dot curve
        dsimp
        fun_prop
      exact fun t => ne_of_gt (mul_pos (by norm_num) (pos t))
    have l : F (curve (Real.sqrt 5)) i j < T+ε := by
      rw [eq]
      linarith [minimax.2.2.1 i j ne]
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds l)] with t ht
    exact fun _ => ht
  obtain ⟨δ,d,k⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show Real.sqrt 5 < Real.sqrt 5 + δ by linarith)
  refine ⟨curve q,⟨22,1+3*q,7-q,0,by simp [curve,rat]⟩,pos _,k ?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]
  linarith

#print axioms minimax
#print axioms strictRat
#print axioms approach
end
end NativeSlotMinimax
