import NativeHopfOptimalArc
import NativeHopfGapNoise
namespace NativeHopfMinimaxArc
open NativeHopfGapNoise NativeHopfGap NativeHopfOptimalArc NativeHopfReduced
noncomputable section

def radius (m j : ℕ) (ε : ℝ) := (2*m+j:ℝ)*ε/j

theorem effective (m j : ℕ) (hj : 0 < j) (x e u v ε : ℝ)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    ∃ t r : ℝ, |t| ≤ radius m j ε ∧ noisy m j x e u v = obs m j (x+t) r := by
  have p : (0:ℝ) < j := by positivity
  refine ⟨err m j u v/j,e+(v-u)/j,?_,?_⟩
  · rw [abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right (bound _ _ _ _ _ hu hv) p.le
  · unfold noisy obs err
    congr 2 <;> field_simp <;> ring

theorem realize (m j : ℕ) (hj : 0 < j) (x t r ε : ℝ) (ht : |t| ≤ radius m j ε) :
    ∃ e u v : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ noisy m j x e u v = obs m j (x+t) r := by
  let D := (2*m+j:ℝ)
  have p : 0 < D := by unfold D; positivity
  have q : (0:ℝ) < j := by positivity
  let u := j*t/D
  have b : |u| ≤ ε := by
    unfold u
    rw [abs_div,abs_of_pos p,abs_mul,abs_of_pos q,div_le_iff₀ p]
    unfold radius at ht
    unfold D
    linarith [(le_div_iff₀ q).mp ht]
  refine ⟨r+2*t/D,u,-u,b,by simpa using b,?_⟩
  unfold noisy obs u
  congr 2 <;> field_simp <;> unfold D <;> ring

def accuracy (m j : ℕ) (R ε A : ℝ) :=
  ∃ D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, ∀ x e u v,
    |x| ≤ R → |u| ≤ ε → |v| ≤ ε → |D (noisy m j x e u v)-x| ≤ A

theorem lower (m j : ℕ) (hj : 0 < j) (R ε A b : ℝ) (hb : 0 ≤ b) (hR : b ≤ R)
    (h : accuracy m j R ε A) (z : ℝ) (hz : |z-b| ≤ radius m j ε)
    (e r : ℝ) (eq : obs m j z e = obs m j (-z) r) : b ≤ A := by
  obtain ⟨D,d⟩ := h
  obtain ⟨a,u,v,hu,hv,f⟩ := realize m j hj b (z-b) e ε hz
  obtain ⟨c,s,t,hs,ht,g⟩ := realize m j hj (-b) (-(z-b)) r ε (by rwa [abs_neg])
  rw [add_sub_cancel,eq] at f
  rw [show -b + -(z-b) = -z by ring] at g
  have x := d b a u v (by rwa [abs_of_nonneg hb]) hu hv
  have y := d (-b) c s t (by rwa [abs_neg,abs_of_nonneg hb]) hs ht
  rw [f] at x
  rw [g] at y
  linarith [(abs_le.mp x).1,(abs_le.mp y).2]

theorem minimax (m j : ℕ) (hj : 0 < j) (R ε A : ℝ) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hlim : R ≤ 128/gap m j) :
    accuracy m j R ε A ↔
      (if R + radius m j ε < 128/gap m j then min R (radius m j ε) else R) ≤ A := by
  have p := NativeHopfUniformArc.positive m j hj
  have z : 0 ≤ radius m j ε := by unfold radius; positivity
  have trivialBound (h : R ≤ A) : accuracy m j R ε A := by
    refine ⟨fun _ => 0,fun x _ _ _ hx _ _ => ?_⟩
    simpa using hx.trans h
  split
  · next safe =>
      constructor
      · intro h
        let b := min R (radius m j ε)
        have hb := le_min hR z
        apply lower m j hj R ε A b hb (min_le_left _ _) h 0 _ 0 0 (by rw [neg_zero])
        rw [zero_sub,abs_neg,abs_of_nonneg hb]
        exact min_le_right _ _
      · intro h
        rcases min_le_iff.mp h with ha|ha
        · exact trivialBound ha
        refine ⟨decode m j,fun x e u v hx hu hv => ?_⟩
        obtain ⟨t,r,ht,q⟩ := effective m j hj x e u v ε hu hv
        have b : |gap m j*(x+t)| < 128 := by
          rw [abs_mul,abs_of_pos p,mul_comm,← lt_div_iff₀ p]
          exact ((abs_add_le _ _).trans (add_le_add hx ht)).trans_lt safe
        rw [q,full _ _ hj _ _ b,add_sub_cancel_left]
        exact ht.trans ha
  · next pastEndpoint =>
      refine ⟨fun h => ?_,trivialBound⟩
      obtain ⟨e,r,t⟩ := endpoints m j hj
      apply lower m j hj R ε A R hR le_rfl h _ _ e r t
      rw [abs_of_nonneg (sub_nonneg.mpr hlim)]
      linarith

#print axioms minimax
#print axioms lower
end
end NativeHopfMinimaxArc
