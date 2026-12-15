import NativeSlotRelativeAngle
namespace NativeSlotPhaseRigidity
open Real Filter NativeSlotRelativeAngle NativeSlotDirectional NativeSlotProjectedCorner
open NativeSlotScalarCode NativeSlotRobustHit NativeSlotEighteen NativeSlotCycle
open NativeSlotFiniteProbe NativeSlotEnergyEquivalence
open scoped Topology
noncomputable section

theorem nonneg (s : ℝ) : 0 ≤ atom s := by
  unfold atom mass
  split
  · exact mul_nonneg (exp_pos _).le ArithmeticFunction.vonMangoldt_nonneg
  simp

theorem opposite (y h u g : ℝ) (e : ℝ)
    (he : ∀ i, |readings y h i + readings u g i| ≤ e) (k : Fin 18) :
    atom (y+k.val*h) + atom (u+k.val*g) ≤ 36*e := by
  let v := fun x => scan y h x + scan u g x
  have pad : padded v := by
    unfold padded v
    rw [(edge y h).1,(edge u g).1,(edge y h).2,(edge u g).2]
    constructor <;> ring
  have d := noise v e pad he k
  have a : delta v k = (atom (y+k.val*h)+atom (u+k.val*g))*alt k/9 := by
    unfold delta v
    linarith only [isolate y h k,isolate u g k]
  rw [a,abs_div,abs_mul,abs_of_nonneg (add_nonneg (nonneg _) (nonneg _))] at d
  simp [alt] at d
  linarith

theorem rigidity (rh : RiemannHypothesis) (φ ψ : Fin 18 → ℝ → ℝ) (c : ℝ)
    (hc : ∀ i, Tendsto (fun t => cos (φ i t-ψ i t)) (𝓝[>] 0) (𝓝 c))
    (y h u g : ℝ) (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g) :
    (∀ i, Tendsto (fun t => (D (φ i t) (ψ i t) (t*probe y h t i) (t*probe u g t i)/t)^2)
      (𝓝[>] 0) (𝓝 0)) ↔
    (∀ i : Fin 18, atom (y+i.val*h) = atom (u+i.val*g)) ∧
      (c = 1 ∨ ∀ i : Fin 18, atom (y+i.val*h) = 0) := by
  by_cases t : c = 1
  · subst c
    simp only [aligned rh φ ψ hc y h u g p q r s,true_or,and_true]
  have lo : -1 ≤ c := ge_of_tendsto (hc 0) (Eventually.of_forall fun _ => neg_one_le_cos _)
  have hi : c < 1 := lt_of_le_of_ne
    (le_of_tendsto (hc 0) (Eventually.of_forall fun _ => cos_le_one _)) t
  have l (i) := relative (φ i) (ψ i) _ _ _ _ c (tendsto_pi_nhds.mp (limit rh y h p q) i)
    (tendsto_pi_nhds.mp (limit rh u g r s) i) (hc i)
  constructor
  · intro z
    have sum (i) : |readings y h i+readings u g i| ≤ 0 := by
      have b := tendsto_nhds_unique (l i) (z i)
      let a := readings y h i
      let d := readings u g i
      change a^2+d^2-2*a*d*c = 0 at b
      have e : (1-c)*(a+d)^2 + (1+c)*(a-d)^2 = 0 := by linarith
      have f := mul_nonneg (show 0 ≤ 1+c by linarith) (sq_nonneg (a-d))
      have j : a+d = 0 := by
        by_contra n
        linarith [mul_pos (sub_pos.mpr hi) (sq_pos_of_ne_zero n)]
      change |a+d| ≤ 0
      simp [j]
    have zero (k : Fin 18) : atom (y+k.val*h) = 0 ∧ atom (u+k.val*g) = 0 := by
      have m := opposite y h u g 0 sum k
      constructor <;> linarith [nonneg (y+k.val*h),nonneg (u+k.val*g)]
    exact ⟨fun i => (zero i).1.trans (zero i).2.symm,Or.inr fun i => (zero i).1⟩
  rintro ⟨eq,hz⟩ i
  have a := hz.resolve_left t
  have b (j : Fin 18) : atom (u+j.val*g) = 0 := (eq j).symm.trans (a j)
  simpa [readings,scan,a,b] using l i

#print axioms opposite
#print axioms rigidity
end
end NativeSlotPhaseRigidity
