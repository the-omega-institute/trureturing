import NativeSlotSharpRaw
import NativeSlotEquivalence
namespace NativeSlotRawPhase
open NativeSlotSharpRaw NativeSlotTangent NativeSlotAngle NativeSlotEquivalence Finset
noncomputable section

def readPhase (f : V → ℂ) (x : ℝ) :=
  phase (fun u => (f u).im) (fun u => (f u).re) x

def rate (x : ℝ) (w : V) := 2/63 * dot x w

theorem response (f : V → ℂ) (s : Stable f (4/21)) (a : Works f)
    (x : ℝ) (u : ℝ → V) (w : V) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0) :
    HasDerivAt (fun t => readPhase f x (u t)) (rate x w) 0 := by
  refine (localPhase (fun v => (f v).im) (fun v => (f v).re) x ?_ ?_ u w h d).2
  · intro t
    have j : graph t = NativeSlotOffset.data t := by
      funext i
      simp only [graph,NativeSlotOffset.data,add_comm t]
    rw [j,forced f _ s a t]
    exact ⟨rfl,rfl⟩
  · intro v z
    have b := s v z
    rw [Complex.sq_norm,Complex.normSq_apply] at b
    simp only [Complex.sub_re,Complex.sub_im,← sq] at b
    rw [add_comm]
    exact b

theorem across (f g : V → ℂ) (s : Stable f (4/21)) (a : Works f)
    (b : Stable g (4/21)) (c : Works g)
    (x : ℝ) (u v : ℝ → V) (w z : V) (h : u 0 = graph x) (k : v 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
    (r : ∀ i, HasDerivAt (fun t => v t i) (z i) 0) :
    deriv (fun t => readPhase f x (u t)) 0 = deriv (fun t => readPhase g x (v t)) 0 ↔
      proj x w = proj x z := by
  rw [(response f s a x u w h d).deriv,(response g b c x v z k r).deriv,same]
  simp only [rate,dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  constructor <;> intro l <;> linarith

def liftRate (x q : ℝ) : V := fun i => q/6*tangent x i

theorem realization (x q : ℝ) :
    rate x (liftRate x q) = q ∧ cost (liftRate x q) = 21/4*q^2 := by
  have e : ∑ i, tangent x i ^ 2 = 189 := by
    have j := NativeSlotSpeed.energy x
    rw [← Fin.sum_univ_eq_sum_range (fun k => NativeSlotSpeed.speed (NativeSlotFirst.θ k+x)^2) 18] at j
    exact j
  simp only [rate,dot,liftRate,cost,mul_pow,mul_assoc,← sq,← mul_sum,e]
  constructor <;> ring

theorem optimal (x q : ℝ) (w : V) (h : rate x w = q) :
    21/4*q^2 ≤ cost w ∧ (21/4*q^2 = cost w ↔ w = liftRate x q) := by
  have p : proj x w = liftRate x q := by
    funext i
    unfold proj liftRate
    rw [← h,rate]
    ring
  have m := NativeSlotEquivalence.minimum x w w rfl
  rw [p,(realization x q).2] at m
  exact m

def silent (x : ℝ) : Set V := {w | dot x w = 0}
def perp (A : Set V) : Set V := {w | ∀ z ∈ A, ∑ i, z i*w i = 0}

theorem doublePerp (x : ℝ) : perp (perp (silent x)) = silent x := by
  ext w
  constructor
  · intro h
    change ∑ i, w i*tangent x i = 0
    simpa only [mul_comm] using h (tangent x) (fun _ j => j)
  · intro h z hz
    simpa only [mul_comm] using hz w h

theorem recover (x q : ℝ) (w : V) :
    rate x w = q ↔ w - liftRate x q ∈ perp (perp (silent x)) := by
  rw [doublePerp]
  change rate x w = q ↔ dot x (w - liftRate x q) = 0
  have e := (realization x q).1
  have sub : dot x (w - liftRate x q) = dot x w - dot x (liftRate x q) := by
    simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [sub]
  unfold rate at e ⊢
  constructor <;> intro h <;> linarith

#print axioms doublePerp
#print axioms recover
#print axioms response
#print axioms across
#print axioms realization
#print axioms optimal
end
end NativeSlotRawPhase
