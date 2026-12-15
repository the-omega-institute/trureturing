import NativeTransferCertificate
import NativeTransferRoot
namespace NativeTransferBox
open NativeTransferRoot NativeTransferEndpoints NativeTransferBudget NativeTransferRayleigh
open NativeTransferPerron NativeTransferInactive Finset Metric
noncomputable section

def center (i : Fin 11) : ℝ :=
  ([0.0531654357438750215867014484149775704165953162,
    0.144627026831941877399442852885892139289452803,
    22.0298625316760965701226416333082818452234377,
    0.603785275145186861285084538756458204194695489,
    0.460515076838727643606645335244471727992209643,
    0.561486187799017145144120231042885575078561956,
    0.719168945823922278679563891423856381405759437,
    0.543536890441892490231806425358885447281827758,
    0.632599365029260937219647804502990870020049885,
    0.756568642300830206990177204886203984677714692,
    0.940968405605921843941241593047352519407355565] : List ℝ)[i.val]'(by exact i.isLt)

def digits (i : Fin 11) : ℕ :=
  ([53165,144627,22029862,603785,460515,561486,719168,543536,632599,756568,940968] : List ℕ)[i.val]'(by exact i.isLt)

def radius : ℝ := 1/10^36

theorem enclosed (z : E) (hz : z ∈ closedBall center radius) (i : Fin 11) :
    box (z i) (digits i) := by
  have t := (norm_le_pi_norm (z-center) i).trans
    (show ‖z-center‖ ≤ radius by rw [← dist_eq_norm]; exact hz)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at t
  have a : (digits i:ℝ)/1000000 ≤ center i-radius ∧
      center i+radius ≤ ((digits i:ℝ)+1)/1000000 := by
    fin_cases i <;> norm_num [digits,center,radius]
  unfold box
  constructor <;> linarith

def vec4 (z : E) (i : ℕ) := if h : i < 3 then z ⟨4+i,by omega⟩ else 1
def vec5 (z : E) (i : ℕ) := if h : i < 4 then z ⟨7+i,by omega⟩ else 1

theorem verified (z : E) (hz : z ∈ closedBall center radius)
    (h4 : grad (Real.sqrt 3) (coeff (z 3) (vec4 z) (vec5 z)) (budget (Real.sqrt 3) 0 (z 0) (z 1)) 4 = 0)
    (h5 : grad (Real.sqrt 3) (coeff (z 3) (vec4 z) (vec5 z)) (budget (Real.sqrt 3) 0 (z 0) (z 1)) 5 = 0)
    (e4 : ∀ u, form 4 (fun i => i.val < 6) (budget (Real.sqrt 3) 0 (z 0) (z 1)) (vec4 z) u =
      (z 2) * ∑ i ∈ range 4, (vec4 z) i*u i)
    (e5 : ∀ u, form 5 (fun i => ¬ i.val < 6) (budget (Real.sqrt 3) 0 (z 0) (z 1)) (vec5 z) u =
      (z 2) * ∑ i ∈ range 5, (vec5 z) i*u i) :
    let x := budget (Real.sqrt 3) 0 (z 0) (z 1)
    (∀ m ≤ 3, ∀ y : ℕ → ℝ, 0 < ∑ i ∈ range m, y i^2 →
      block m (1-Real.sqrt 3*((z 0)+(z 1))) y < (z 2) * ∑ i ∈ range m, y i^2) ∧
    left x (vec4 z) = (z 2) * ∑ i ∈ range 4, (vec4 z) i^2 ∧
    right x (vec5 z) = (z 2) * ∑ i ∈ range 5, (vec5 z) i^2 ∧
    (∀ y, left x y ≤ (z 2) * ∑ i ∈ range 4, y i^2) ∧
    (∀ y, right x y ≤ (z 2) * ∑ i ∈ range 5, y i^2) ∧
    (∀ (u : Fin 4 → ℝ) (A B : ℝ), (∀ j, 0 ≤ u j) →
      (∀ i, 0 < budget (Real.sqrt 3) u A B i) →
      (∀ y, left (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 4, y i^2) →
      (∀ y, right (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 5, y i^2) →
      (∀ j, u j = 0) ∧ A = (z 0) ∧ B = (z 1)) := by
  have h := enclosed z hz
  have pos (i : Fin 11) : 0 < z i := by
    have p : 0 < digits i := by fin_cases i <;> norm_num [digits]
    exact lt_of_lt_of_le (by positivity : (0:ℝ) < (digits i:ℝ)/1000000) (h i).1
  have hv (i : ℕ) : 0 < vec4 z i := by
    unfold vec4
    split
    · exact pos _
    · norm_num
  have hw (i : ℕ) : 0 < vec5 z i := by
    unfold vec5
    split
    · exact pos _
    · norm_num
  have hl : 22 ≤ z 2 := by
    have p := (h 2).1
    norm_num [digits] at p
    linarith
  have unit : box 1 1000000 := by norm_num [box]
  exact NativeTransferCertificate.certificate _ _ _ _ _ (h 0) (h 1) (h 3)
    (h 4) (h 5) (h 6) unit (h 7) (h 8) (h 9) (h 10) unit hv hw _ hl h4 h5 e4 e5

#print axioms verified
#print axioms enclosed
end
end NativeTransferBox
