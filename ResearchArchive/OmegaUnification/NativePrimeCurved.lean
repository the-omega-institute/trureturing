import NativePrimeLeading
namespace NativePrimeCurved
open NativePrimeTangent NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeInvariant NativePrimeSlack NativePrimeLeading NativeHopfOrderPeak
open NativeWords NativeGainRH Quaternion Real Filter Topology
noncomputable section

def F (z : E) := z 3 * z 4 - z 0

theorem ray (t : ℝ) : F (t • v) - F 0 = t^2 := by
  simp [F,v,sq]

theorem cancel (x y : ℝ) : F (obs (rev x y)) = F 0 := by
  change (rightRead (rev x y)).1 * (rightRead (rev x y)).2 - tag (rev x y) = _
  rw [reverseRead,backward]
  simp [F]

theorem reverseFit (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    fits x y (2*|mid x y|) (rev x y) := by
  constructor
  · rw [rev,map_mul]
    simp [X,Y,normSq_def',← sq,Real.cos_sq_add_sin_sq]
  · have u := (midpoint x y |mid x y|).mp ((sharp x y _ hx hy).mpr (by
      rw [mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith))
    intro i
    exact ⟨u i,by rw [sub_self,abs_zero]; positivity⟩

def path (n : ℕ) := rev (squareError n) (squareError n)

theorem contrast :
    (∀ᶠ n in atTop, closeFit 2 path n) ∧
    (∀ n, F (obs (path n)) = F 0) ∧
    ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K →
      ((∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
        |obs (path n) 3 * obs (path n) 4| ≤ C * windowRate n ^ 2) ↔ RiemannHypothesis) := by
  have hp : ∀ᶠ n in atTop, closeFit 2 path n := by
    filter_upwards [vanishes.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n h
    exact reverseFit _ _ (le_of_lt h) (le_of_lt h)
  exact ⟨hp,fun n => cancel _ _,fun P K hk hm =>
    productRH 3 4 (by decide) (by decide) P K hk hm 2 path (hp.mono fun _ h _ => h)⟩

def bend (t : ℝ) : E := fun i => if i = 0 then t else 1

theorem noFactor (G : ℝ × E → ℝ) (hc : ContinuousAt G (0,v))
    (hn : G (0,v) ≠ 0) :
    ¬ ∀ᶠ u in 𝓝 ((0:ℝ),v), F (u.1 • u.2) - F 0 = u.1^2 * G u := by
  intro h
  have a : Continuous bend := by
    apply continuous_pi
    intro i
    unfold bend
    split <;> fun_prop
  have t : Tendsto (fun x : ℝ => (x,bend x)) (𝓝[>] 0) (𝓝 (0,v)) := by
    have b : bend 0 = v := rfl
    rw [← b]
    exact (continuous_id.prodMk a).continuousAt.mono_left nhdsWithin_le_nhds
  have positive : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,e,g⟩ := (positive.and
    (t.eventually (h.and (hc.tendsto.eventually (eventually_ne_nhds hn))))).exists
  change 0 < x at hx
  change F (x • bend x) - F 0 = x^2 * G (x,bend x) at e
  have z : F (x • bend x) - F 0 = 0 := by simp [F,bend]
  exact (mul_ne_zero (pow_ne_zero 2 hx.ne') g) (e.symm.trans z)

#print axioms noFactor
#print axioms contrast
#print axioms ray
end
end NativePrimeCurved
