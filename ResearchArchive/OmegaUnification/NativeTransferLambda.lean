import NativeTransferSparse
namespace NativeTransferLambda
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferEndpoints Metric
noncomputable section

def val (z : E) (i : I) := if i.val < 4 then vec4 z i.val else vec5 z (i.val-4)

theorem formula (z : E) (hz : z ∈ closedBall center radius) (i : I) (hi : i.val < 9) :
    jac z i 2 = -(denominator z i * val z i) := by
  have f (t : ℝ) : cleared (shift z 2 t) i =
      cleared z i - t * (denominator z i * val z i) := by
    have h4 : vec4 (shift z 2 t) = vec4 z := by
      funext n
      unfold vec4
      split
      · simp [shift,axis,show (⟨4+n,by omega⟩ : I) ≠ 2 by intro e; have := congrArg Fin.val e; simp at this; omega]
      · rfl
    have h5 : vec5 (shift z 2 t) = vec5 z := by
      funext n
      unfold vec5
      split
      · simp [shift,axis,show (⟨7+n,by omega⟩ : I) ≠ 2 by intro e; have := congrArg Fin.val e; simp at this; omega]
      · rfl
    have eq (k : I) (h : k ≠ 2) : shift z 2 t k = z k := by simp [shift,axis,h]
    have e : shift z 2 t 2 = z 2 + t := by simp [shift,axis]
    simp only [cleared,NativeTransferSystem.residual,denominator,val,eq 0 (by decide),
      eq 1 (by decide),e,h4,h5,hi,ite_true]
    by_cases h : i.val < 4 <;> simp only [h,ite_true,ite_false] <;> ring
  have d := along z hz i 2
  simp only [f] at d
  apply d.unique
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (denominator z i * val z i)).const_sub
    (cleared z i)

theorem prod (x y a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a*c ≤ x*y ∧ x*y ≤ b*d :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) ((ha.trans hx.1).trans hx.2)⟩

theorem scales (z : E) (hz : z ∈ closedBall center radius) :
    (0.802661 ≤ 1 + z 0 - Real.sqrt 3 * z 1 ∧ 1 + z 0 - Real.sqrt 3 * z 1 ≤ 0.802665) ∧
    (1.260724 ≤ (1+z 0+z 1)*(1+z 1-Real.sqrt 3*z 0) ∧
      (1+z 0+z 1)*(1+z 1-Real.sqrt 3*z 0) ≤ 1.260731) ∧
    (1.197792 ≤ 1+z 0+z 1 ∧ 1+z 0+z 1 ≤ 1.197794) := by
  have a := enclosed z hz 0
  have b := enclosed z hz 1
  norm_num [box,digits] at a b
  have s : 1.73205 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732051 := by
    constructor <;> linarith [NativeTransferCenter.sqrt_bounds]
  have c : 1.197792 ≤ 1+z 0+z 1 ∧ 1+z 0+z 1 ≤ 1.197794 := by constructor <;> linarith
  have u := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s a
  have v := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s b
  refine ⟨by constructor <;> linarith,?_,c⟩
  have w : 1+0.144627-1.732051*0.053166 ≤ 1+z 1-Real.sqrt 3*z 0 ∧
      1+z 1-Real.sqrt 3*z 0 ≤ 1+0.144628-1.73205*0.053165 := by constructor <;> linarith
  have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) c w
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
theorem column (z : E) (hz : z ∈ closedBall center radius) (i : I) :
    |jac z i 2 - J i 2| ≤ 1/5000 := by
  obtain ⟨a,b,c⟩ := scales z hz
  fin_cases i
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 4
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) a t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 5
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) a t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 6
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) a t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [a]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 7
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) b t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 8
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) b t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 9
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) b t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    have t := enclosed z hz 10
    norm_num [box,digits] at t
    have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) b t
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [p]
  · rw [formula z hz _ (by decide)]
    norm_num [val,denominator,vec4,vec5,J,V,abs_le]
    constructor <;> linarith only [c]
  · norm_num [NativeTransferSparse.zero z hz 9 2 (by decide),J,V]
  · norm_num [NativeTransferSparse.zero z hz 10 2 (by decide),J,V]

theorem count :
    (Finset.univ.filter (fun p : I × I => V p.1 p.2 ≠ 0 ∧ p.2 ≠ 2)).card = 70 := by
  decide +kernel

theorem remaining
    (near : ∀ z ∈ closedBall center radius, ∀ i j, V i j ≠ 0 → j ≠ 2 →
      |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferSparse.remaining
  intro z hz i j h
  by_cases e : j = 2
  · subst j
    exact column z hz i
  exact near z hz i j h e

#print axioms count
#print axioms remaining
#print axioms column
#print axioms scales
#print axioms formula
end
end NativeTransferLambda
