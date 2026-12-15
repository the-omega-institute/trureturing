import NativeTransferRayleigh
namespace NativeTransferPerron
open NativeTransferBudget NativeTransferRayleigh Finset
noncomputable section

theorem weighted (s : Finset ℕ) (v z : ℕ → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i ∈ s, z i)^2 ≤ (∑ i ∈ s, v i)*(∑ i ∈ s, z i^2/v i) := by
  have h (i j : ℕ) : 2*(z i*z j) ≤ v i*(z j^2/v j) + z i^2/v i*v j := by
    have a := hv i
    have b := hv j
    field_simp
    nlinarith [sq_nonneg (v i*z j-v j*z i)]
  have t := sum_le_sum (s := s) (fun i _ => sum_le_sum (s := s) (fun j _ => h i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at t
  nlinarith

def line (v : ℕ → ℝ) (i : Fin 16) := v (triple i).1 + 2*v (triple i).2.1

def form (m : ℕ) (p : Fin 16 → Prop) [DecidablePred p] (x : Fin 16 → ℝ)
    (v z : ℕ → ℝ) :=
  (∑ i ∈ range m, v i)*(∑ i ∈ range m, z i) +
    ∑ i, if p i then line v i * line z i / x i else 0

theorem perron (m : ℕ) (p : Fin 16 → Prop) [DecidablePred p] (x : Fin 16 → ℝ)
    (v : ℕ → ℝ) (L : ℝ) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (eig : ∀ u, form m p x v u = L * ∑ i ∈ range m, v i * u i) (z : ℕ → ℝ) :
    form m p x z z ≤ L * ∑ i ∈ range m, z i^2 := by
  let u := fun i => z i^2/v i
  have e (i : ℕ) : v i*u i = z i^2 := mul_div_cancel₀ _ (hv i).ne'
  have t := eig u
  simp only [e] at t
  rw [← t]
  unfold form
  refine add_le_add (by rw [← sq]; exact weighted _ v z hv) (sum_le_sum fun i _ => ?_)
  split
  · apply div_le_div_of_nonneg_right _ (hx i).le
    have a := hv (triple i).1
    have b := hv (triple i).2.1
    unfold line u
    field_simp
    nlinarith [sq_nonneg (v (triple i).1*z (triple i).2.1-v (triple i).2.1*z (triple i).1)]
  · exact le_rfl

theorem active (x : Fin 16 → ℝ) (v w : ℕ → ℝ) (L : ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i)
    (e4 : ∀ u, form 4 (fun i => i.val < 6) x v u = L * ∑ i ∈ range 4, v i*u i)
    (e5 : ∀ u, form 5 (fun i => ¬ i.val < 6) x w u = L * ∑ i ∈ range 5, w i*u i) :
    left x v = L * ∑ i ∈ range 4, v i^2 ∧
    right x w = L * ∑ i ∈ range 5, w i^2 ∧
    (∀ z, left x z ≤ L * ∑ i ∈ range 4, z i^2) ∧
    (∀ z, right x z ≤ L * ∑ i ∈ range 5, z i^2) := by
  refine ⟨?_,?_,fun z => ?_,fun z => ?_⟩
  · simpa [left,form,line,edge,sq] using e4 v
  · simpa only [right,form,line,edge,sq,ite_not] using e5 w
  · simpa [left,form,line,edge,sq] using perron _ _ _ _ _ hv hx e4 z
  · simpa only [right,form,line,edge,sq,ite_not] using perron _ _ _ _ _ hw hx e5 z

#print axioms active
#print axioms perron
end
end NativeTransferPerron
