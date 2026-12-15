import NativePrimeRotor
namespace NativePrimeStages
open NativeHopfCycle NativeHopfRaw NativeHopfCyclePrime NativeHopfHex NativeHopfTime
open NativeHopfFrame NativeHopfStability NativeHopfRigidity Real Quaternion
noncomputable section

def stage (twice : Bool) (g : Fin 64) (p : Quaternion ℝ) (x : ℝ) :=
  let u := step g p
  let v := step g (p * rot x)
  if twice then loss (step g u) (step g v) first else loss u v first

theorem splitLoss (g : Fin 64) (p : Quaternion ℝ) (hp : normSq p = 1) (x : ℝ) :
    loss p (p * rot x) first = 0 ∧
    stage false g p x = 4*sin (π*x/256)^2 ∧
    stage true g p x = 4*sin (π*x/256)^2 := by
  have z : loss p (p * rot x) first = 0 := by
    have e : H (rot x) first = first := by
      change H (rot x) axisI = axisI
      rw [← NativeHopfRaw.blind]
      simp [H]
    rw [loss,compose,e,sub_self,map_zero]
  have q : normSq (p * rot x) = 1 := by rw [map_mul,hp,normalized,mul_one]
  have r : normSq (right g) = 1 := by rw [right,normSq_star,unit]
  have a : dot first first = 1 := by norm_num [first,axis,dot]
  have b := direction r (v := first) rfl a
  have inv : star p * p = 1 := by rw [star_mul_self,hp,coe_one]
  have u : loss (step g p) (step g (p * rot x)) first = 4*sin (π*x/256)^2 := by
    rw [← exact_loss g]
    change loss (step g p) (step g (p * rot x)) first =
      loss (step g 1) (step g (rot x)) first
    unfold step
    rw [transport (unit _),transport (unit _),loss_eq hp q b,
      loss_eq (map_one _) (normalized x) b]
    simp only [drift,← mul_assoc,inv,one_mul,star_one]
  refine ⟨z,u,?_⟩
  have t := invariant g p hp x
  unfold energy3 at t
  dsimp only at t
  rw [z,u] at t
  simp only [stage,ite_true]
  linarith

open NativePrimeRotor NativePrimeMoment NativePrimeCover NativeWords Filter

def picked (A : Kernel) (t : ℕ → Bool) (g : ℕ → Fin 64)
    (p : ℕ → Quaternion ℝ) (k : ℕ → ℤ) :=
  avg A (fun j => stage (t j) (g j) (p j) (squareError j + 256*(k j:ℝ)))

theorem half (A : Kernel) (t : ℕ → Bool) (g : ℕ → Fin 64)
    (p : ℕ → Quaternion ℝ) (hp : ∀ j ∈ A.support, normSq (p j) = 1) (k : ℕ → ℤ) :
    NativePrimeRotor.total A g p k = 2*picked A t g p k := by
  unfold NativePrimeRotor.total picked avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j h
  have w := splitLoss (g j) (p j) (hp j h) (squareError j + 256*(k j:ℝ))
  dsimp only
  rw [invariant _ _ (hp j h)]
  cases t j
  · rw [w.2.1]; ring
  · rw [w.2.2]; ring

theorem pickedRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (hg : 0 ≤ G)
    (hk : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2)
    (t : ℕ → ℕ → Bool) (g : ℕ → ℕ → Fin 64) (p : ℕ → ℕ → Quaternion ℝ)
    (hp : ∀ n, ∀ j ∈ (A n).support, normSq (p n j) = 1) (k : ℕ → ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      picked (A n) (t n) (g n) (p n) (k n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  rw [← rotorRH P A G K hg hk h s g p hp k]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [c] with n u
    intro v
    rw [half _ (t n) _ _ (hp n)]
    linarith [u v,sq_nonneg (C*windowRate n)]
  · rintro ⟨C,hC,c⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with n u
    intro v
    have z := u v
    rw [half _ (t n) _ _ (hp n)] at z
    linarith [sq_nonneg (C*windowRate n)]

#print axioms half
#print axioms pickedRH
#print axioms splitLoss
end
end NativePrimeStages
