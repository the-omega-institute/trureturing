import NativeTransferEndpoints
import NativeTransferPerron
import NativeTransferInactive
namespace NativeTransferCertificate
open NativeTransferBudget NativeTransferRayleigh NativeTransferEndpoints
open NativeTransferPerron NativeTransferInactive Finset
noncomputable section

theorem certificate (a b t : ℝ) (v w : ℕ → ℝ)
    (ha : box a 53165) (hb : box b 144627)
    (ht : box t 603785)
    (v0 : box (v 0) 460515)
    (v1 : box (v 1) 561486)
    (v2 : box (v 2) 719168)
    (v3 : box (v 3) 1000000)
    (w0 : box (w 0) 543536)
    (w1 : box (w 1) 632599)
    (w2 : box (w 2) 756568)
    (w3 : box (w 3) 940968)
    (w4 : box (w 4) 1000000)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (L : ℝ) (hl : 22 ≤ L)
    (h4 : grad (Real.sqrt 3) (coeff t v w) (budget (Real.sqrt 3) 0 a b) 4 = 0)
    (h5 : grad (Real.sqrt 3) (coeff t v w) (budget (Real.sqrt 3) 0 a b) 5 = 0)
    (e4 : ∀ u, form 4 (fun i => i.val < 6) (budget (Real.sqrt 3) 0 a b) v u =
      L * ∑ i ∈ range 4, v i*u i)
    (e5 : ∀ u, form 5 (fun i => ¬ i.val < 6) (budget (Real.sqrt 3) 0 a b) w u =
      L * ∑ i ∈ range 5, w i*u i) :
    let x := budget (Real.sqrt 3) 0 a b
    (∀ m ≤ 3, ∀ z : ℕ → ℝ, 0 < ∑ i ∈ range m, z i^2 →
      block m (1-Real.sqrt 3*(a+b)) z < L * ∑ i ∈ range m, z i^2) ∧
    left x v = L * ∑ i ∈ range 4, v i^2 ∧
    right x w = L * ∑ i ∈ range 5, w i^2 ∧
    (∀ z, left x z ≤ L * ∑ i ∈ range 4, z i^2) ∧
    (∀ z, right x z ≤ L * ∑ i ∈ range 5, z i^2) ∧
    (∀ (u : Fin 4 → ℝ) (A B : ℝ), (∀ j, 0 ≤ u j) →
      (∀ i, 0 < budget (Real.sqrt 3) u A B i) →
      (∀ z, left (budget (Real.sqrt 3) u A B) z ≤ L * ∑ i ∈ range 4, z i^2) →
      (∀ z, right (budget (Real.sqrt 3) u A B) z ≤ L * ∑ i ∈ range 5, z i^2) →
      (∀ j, u j = 0) ∧ A = a ∧ B = b) := by
  have hd := certified a b t v w ha hb ht v0 v1 v2 v3 w0 w1 w2 w3 w4
  norm_num [box] at ha hb ht
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  have hab : a+b ≤ 1/5 := by linarith
  have hx (i) : 0 < budget (Real.sqrt 3) 0 a b i :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 13/20) (NativeTransferInactive.positive a b pa pb hab i)
  obtain ⟨p,q,r,s⟩ := active _ v w L hv hw hx e4 e5
  refine ⟨?_,p,q,r,s,?_⟩
  · intro m hm z hz
    exact (inactive m hm a b pa pb hab z hz).trans_le (mul_le_mul_of_nonneg_right hl hz.le)
  · intro u A B hu hy b4 b5
    exact NativeTransferRayleigh.unique _ a b A B t L u v w (by positivity) hu
      (by linarith) hv hw hx hy hd h4 h5 p q b4 b5

#print axioms certificate
end
end NativeTransferCertificate
