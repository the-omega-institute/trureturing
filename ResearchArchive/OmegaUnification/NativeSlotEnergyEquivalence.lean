import NativeSlotSpectralEnergy
namespace NativeSlotEnergyEquivalence
open Filter NativeSlotCollision NativeSlotRawCollision NativeSlotMatchedWeights
open NativeSlotWeightedLift NativeSlotFiniteProbe NativeSlotScalarCode NativeSlotSpectralEnergy
open NativeSlotProjectedCorner NativeSlotDirectional NativeSlotEighteen NativeSlotIsolatedHit
open scoped Topology
noncomputable section

theorem same (y h u g : ℝ) :
    readings y h = readings u g ↔
    ∀ i : Fin 18, atom (y+i.val*h) = atom (u+i.val*g) := by
  constructor
  · intro a
    exact recover y h u g (fun i => congrFun a i)
  intro a
  funext j
  simp only [readings,scan,a]

variable (w : Samples) (hc : 0 < w.center) (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i)
include hc hl hr

theorem definite (z : V) : energy w 1 z = 0 ↔ z = 0 := by
  constructor
  · intro e
    let x := rep w 1 z
    let f := fun i => w.left i*x.left i*x.left i+w.right i*x.right i*x.right i
    have nn (a b : ℝ) (p : 0 < a) : 0 ≤ a*b*b := by
      rw [mul_assoc]
      exact mul_nonneg p.le (mul_self_nonneg b)
    have a (i) := nn _ (x.left i) (hl i)
    have b (i) := nn _ (x.right i) (hr i)
    have d (i) : 0 ≤ f i := add_nonneg (a i) (b i)
    have s : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => d i
    change w.center*x.center*x.center + ∑ i, f i = 0 at e
    have zero (r v : ℝ) (p : 0 < r) (q : r*v*v ≤ 0) : v = 0 := by
      by_contra n
      rw [mul_assoc] at q
      exact (not_lt.mpr q) (mul_pos p (mul_self_pos.mpr n))
    have c0 := zero _ x.center hc (by linarith)
    rw [← reads w hl hr 1 one_pos z]
    funext i
    have le := Finset.single_le_sum (f := f) (fun j _ => d j) (Finset.mem_univ i)
    have fi : f i ≤ 0 := by linarith [nn _ x.center hc]
    unfold f at fi
    have l := zero _ (x.left i) (hl i) (by linarith [b i])
    have r := zero _ (x.right i) (hr i) (by linarith [a i])
    change (x.left i+x.right i-2*x.center)/1 = 0
    rw [l,r,c0]
    norm_num
  rintro rfl
  simp [energy,dotW,rep,c]

theorem vanish (P : ℝ → V) (z : V) (lim : Tendsto P (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun t => energy w t (P t)/t^2) (𝓝[>] 0) (𝓝 0) ↔ z = 0 := by
  have a : Continuous (fun v : V => energy w 1 v) := by
    simp only [energy,dotW,rep,c]
    fun_prop
  have b : Tendsto (fun t => energy w t (P t)/t^2) (𝓝[>] 0) (𝓝 (energy w 1 z)) := by
    apply (a.continuousAt.tendsto.comp lim).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p : 0 < t := ht
    rw [scale w t, mul_div_cancel_left₀ _ (pow_ne_zero 2 p.ne')]
    rfl
  rw [← definite w hc hl hr z]
  exact ⟨fun h => tendsto_nhds_unique b h,fun e => e ▸ b⟩

theorem compareScans (rh : RiemannHypothesis) (y h u g : ℝ)
    (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g) :
    Tendsto (fun t => energy w t (probe y h t - probe u g t)/t^2) (𝓝[>] 0) (𝓝 0) ↔
    ∀ i : Fin 18, atom (y+i.val*h) = atom (u+i.val*g) := by
  rw [vanish w hc hl hr _ _ ((limit rh y h p q).sub (limit rh u g r s)),sub_eq_zero,same]

theorem noHits (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    Tendsto (fun t => energy w t (probe y h t)/t^2) (𝓝[>] 0) (𝓝 0) ↔
    ∀ i, ¬ Hit y h i := by
  have z : readings 0 0 = 0 := by
    funext i
    simp [readings,scan,atom,NativeSlotProjectedCorner.mass]
  rw [vanish w hc hl hr _ _ (limit rh y h p q),← z,same]
  simp [← support,atom,NativeSlotProjectedCorner.mass]

#print axioms definite
#print axioms compareScans
#print axioms noHits
end
end NativeSlotEnergyEquivalence
