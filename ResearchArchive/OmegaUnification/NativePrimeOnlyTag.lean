import NativePrimeMany
import NativePrimeInvariant
namespace NativePrimeOnlyTag
open NativePrimeMany NativePrimeInvariant NativePrimeOrderNoise NativePrimeSigned
open NativePrimeSignedOrder NativeHopfOrderPeak Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

theorem varies (u v : ℝ) (hu : u ≠ 0) (b : |u| ≤ 1/4) (c : |v| ≤ 1/4)
    (k : ℝ) (h : ∀ᶠ t in 𝓝 (1:ℝ), 2*(t*u)*rad u v t = k) : False := by
  have bu : u^2 ≤ 1/16 := by nlinarith [sq_abs u,abs_nonneg u]
  have bv : v^2 ≤ 1/16 := by nlinarith [sq_abs v,abs_nonneg v]
  have d : ContinuousAt (fun t : ℝ => 1-(t*u)^2-(v/t)^2) 1 := by
    fun_prop (disch := norm_num)
  have p : 0 < 1-(1*u)^2-(v/1)^2 := by linarith
  have a := d.eventually (lt_mem_nhds p)
  have j : ∀ᶠ t : ℝ in 𝓝 1, t^2 < 2 :=
    (show ContinuousAt (fun t : ℝ => t^2) 1 by fun_prop).eventually
      (gt_mem_nhds (by norm_num : (1:ℝ)^2 < 2))
  obtain ⟨t,⟨⟨e,l⟩,m⟩,gt⟩ := (((h.and a).and j).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))).and self_mem_nhdsWithin |>.exists
  change 1 < t at gt
  change 0 < 1-(t*u)^2-(v/t)^2 at l
  have tn : t ≠ 0 := by linarith
  have eq : t*rad u v t = rad u v 1 := by
    apply mul_left_cancel₀ (show 2*u ≠ 0 by positivity)
    linarith [h.self_of_nhds]
  have r := congrArg (fun x : ℝ => x^2) eq
  rw [mul_pow,rad,rad,sq_sqrt l.le,sq_sqrt p.le] at r
  have z : (t^2-1)*(1-(t^2+1)*u^2) = 0 := by
    have f : t^2*(v/t)^2 = v^2 := by field_simp
    linarith
  exact (mul_pos (by nlinarith : 0 < t^2-1)
    (by nlinarith [mul_le_mul_of_nonneg_right m.le (sq_nonneg u)] : 0 < 1-(t^2+1)*u^2)).ne' z

theorem variesRight (u v : ℝ) (hv : v ≠ 0) (b : |u| ≤ 1/4) (c : |v| ≤ 1/4)
    (k : ℝ) (h : ∀ᶠ t in 𝓝 (1:ℝ), 2*(v/t)*rad u v t = k) : False := by
  have d : Tendsto (fun t : ℝ => t⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 (1:ℝ))).inv₀ (by norm_num)
  apply varies v u hv c b k
  filter_upwards [d.eventually h] with t e
  change 2*(v/t⁻¹)*rad u v t⁻¹ = k at e
  have a : rad u v t⁻¹ = rad v u t := by
    unfold rad
    rw [div_inv_eq_mul,div_eq_mul_inv]
    congr 1
    ring
  rwa [a,div_inv_eq_mul,mul_comm v t] at e

theorem onlyTag (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4)
    (nx : x ≠ 0) (ny : y ≠ 0) (i : Fin 5) :
    (∃ k : ℝ, ∀ p : Q, fits x y |mid x y| p → obs p i = k) ↔ i = 0 := by
  constructor
  swap
  · rintro rfl
    exact ⟨mid x y,fun _ h => lock h⟩
  rintro ⟨k,constant⟩
  let a := cos x*cos y
  let u := sin x*cos y
  let v := cos x*sin y
  let w := sin x*sin y
  have sx := small x hx
  have sy := small y hy
  have px : 0 < cos x := by linarith [abs_nonneg (sin x)]
  have py : 0 < cos y := by linarith [abs_nonneg (sin y)]
  have h : |u|+|v| < a := by
    unfold u v a
    rw [abs_mul,abs_mul,abs_of_nonneg px.le,abs_of_nonneg py.le]
    linarith [mul_lt_mul_of_pos_right sx py,mul_lt_mul_of_pos_left sy px]
  have nz (z : ℝ) (hz : |z| ≤ 1/4) (ne : z ≠ 0) : sin z ≠ 0 := by
    have b := mt (NativePrimeSignedOrder.zero z (by linarith)).mp ne
    intro l
    simp [formula,sin_two_mul,l] at b
  have hw : w ≠ 0 := mul_ne_zero (nz x hx nx) (nz y hy ny)
  have n : a^2+u^2+v^2+w^2 = 1 := by
    unfold a u v w
    linear_combination (cos y^2+sin y^2)*cos_sq_add_sin_sq x + cos_sq_add_sin_sq y
  have f : rotor x y = (⟨a,u,v,w⟩ : Q) := by
    ext <;> simp [rotor,X,Y,a,u,v,w]
  have g : rev x y = (⟨a,u,v,-w⟩ : Q) := by
    ext <;> simp [rev,X,Y,a,u,v,w] <;> ring
  have z : |signed x*signed y|/2 = 2*a*|w| := by
    rw [formula,formula,sin_two_mul,sin_two_mul,
      show 2*sin x*cos x*(2*sin y*cos y) = 4*a*w by unfold a w; ring,
      abs_mul,abs_of_nonneg (by unfold a; positivity : 0 ≤ 4*a)]
    ring
  have l := near a u v w h hw n
  have r := near a u v (-w) h (neg_ne_zero.mpr hw) (by rw [neg_sq]; exact n)
  simp only [abs_neg] at r
  have event : ∀ᶠ t in 𝓝 (1:ℝ), obs (path u v t) i = k := by
    filter_upwards [l,r] with t b c
    apply constant
    refine ⟨b.2.2.1,fun j => ?_⟩
    rw [f,g,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),z]
    exact ⟨b.2.2.2 j,c.2.2.2 j⟩
  have bu : |u| ≤ 1/4 := by
    rw [show u = sin x*cos y by rfl,abs_mul,abs_of_pos py]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one y)).trans (abs_sin_le_abs.trans hx)
  have bv : |v| ≤ 1/4 := by
    rw [show v = cos x*sin y by rfl,abs_mul,abs_of_pos px,mul_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one x)).trans (abs_sin_le_abs.trans hy)
  have b := varies u v (mul_ne_zero (nz x hx nx) py.ne') bu bv k
  have c := variesRight u v (mul_ne_zero px.ne' (nz y hy ny)) bu bv k
  simp only [coords] at event
  fin_cases i
  · rfl
  · exact (b event).elim
  · exact (c event).elim
  · exact (b event).elim
  · exact (c event).elim

#print axioms onlyTag
end
end NativePrimeOnlyTag
