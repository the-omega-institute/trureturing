/- GID: D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity
   mirror-E: none(waiver:scoped-common-C3-gram-sector)
   anchors: []
   utility: none
   digest: Matched Gram cofactors recover common signed parity without choosing a site sign gauge. -/
import D5.S3.Quantum.FourierCircuit.ActualBornAdjugate
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity

private theorem matched_pair_ratios (x y z w : ℝ)
    (hx : x≠0) (hz : z≠0) (hxy : y^2=x^2) (hzw : w^2=z^2) :
    ∃ s t : ℝ, s^2=1 ∧ t^2=1 ∧ y=s*x ∧ w=t*z := by
  refine ⟨y/x,w/z,?_,?_,?_,?_⟩
  · rw [div_pow,hxy,div_self (pow_ne_zero _ hx)]
  · rw [div_pow,hzw,div_self (pow_ne_zero _ hz)]
  · rw [div_mul_cancel₀ _ hx]
  · rw [div_mul_cancel₀ _ hz]

/-- Two dense balanced null lines that are orthogonal have the same
signed-matching gauge: their two within-pair ratio products agree. -/
private theorem orthogonal_signed_matching
    (a b c d s t u v : ℝ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hs : s^2=1) (ht : t^2=1) (hu : u^2=1) (hv : v^2=1)
    (horth : a*c*(1+s*u)+b*d*(1+t*v)=0) : s*t=u*v := by
  have unitCases (k : ℝ) (h : k^2=1) : k=1 ∨ k= -1 := by
    have f : (k-1)*(k+1)=0 := by nlinarith
    rcases mul_eq_zero.mp f with e|e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases unitCases s hs with rfl|rfl <;> rcases unitCases t ht with rfl|rfl <;>
    rcases unitCases u hu with rfl|rfl <;> rcases unitCases v hv with rfl|rfl <;>
    norm_num at horth ⊢
  all_goals
    rcases horth with K|K <;> contradiction

/-- Pair Heron excludes single-pair supported matched kernel vectors using
only the two literal rows on that pair. -/
private theorem single_pair_impossible (x y e : ℝ)
    (h1 : x+e*y=0) (h2 : e*x+y=0) (he : e^2<1) :
    x=0 ∧ y=0 := by
  have hz : (1-e^2)*x=0 := by nlinarith [congrArg (fun q : ℝ => e*q) h2]
  have hx : x=0 := (mul_eq_zero.mp hz).resolve_left (by linarith)
  exact ⟨hx,by rw [hx,mul_zero,zero_add] at h2; exact h2⟩

open ActualBornAdjugate Matrix

/-- Mate columns 0 and 1, and 2 and 3, with the second pair carrying the
relative sign that is common across the two sectors. -/
def signedMatch (e : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![w 1, w 0, e*w 3, e*w 2]

private theorem physical_axis_matches (a b : Fin 4 → ℂ)
    (hn : ∀ i, Complex.normSq (a i) + Complex.normSq (b i) = 1)
    (hf : Function.Injective (actualBloch a b).transpose.mulVec)
    (hcut0 : (bornGram a b 0 1)^2 < 1) (hcut1 : (bornGram a b 2 3)^2 < 1)
    (hc0 : (bornGram a b).adjugate 0 0 = (bornGram a b).adjugate 1 1)
    (hc1 : (bornGram a b).adjugate 2 2 = (bornGram a b).adjugate 3 3) :
    let w := axis (actualBloch a b)
    w 0 ≠ 0 ∧ w 2 ≠ 0 ∧
      ∃ s t : ℝ, s^2 = 1 ∧ t^2 = 1 ∧ w 1 = s*w 0 ∧ w 3 = t*w 2 := by
  intro w
  obtain ⟨hnz, hker, hadj⟩ := actualRankThreeKernelAxis a b hn hf
  change w ≠ 0 at hnz
  have hwker : (bornGram a b) *ᵥ w = 0 := (hker w).2 ⟨1, by change w = (1 : ℝ) • w; simp⟩
  change ∀ i j, (bornGram a b).adjugate i j = w i * w j at hadj
  have e0 : (w 1)^2 = (w 0)^2 := by
    rw [hadj, hadj] at hc0
    simpa only [pow_two] using hc0.symm
  have e1 : (w 3)^2 = (w 2)^2 := by
    rw [hadj, hadj] at hc1
    simpa only [pow_two] using hc1.symm
  have hrow (i : Fin 4) :
      bornGram a b i 0*w 0 + bornGram a b i 1*w 1 +
        bornGram a b i 2*w 2 + bornGram a b i 3*w 3 = 0 := by
    have he := congrFun hwker i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using he
  have hzero : w 0 = 0 → w 1 = 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at e0
    exact (mul_eq_zero.mp (by simpa only [pow_two] using e0)).elim id id
  have htwo : w 2 = 0 → w 3 = 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at e1
    exact (mul_eq_zero.mp (by simpa only [pow_two] using e1)).elim id id
  have h0 : w 0 ≠ 0 := by
    intro ha
    have hb := hzero ha
    have h2 := hrow 2
    have h3 := hrow 3
    simp [ha, hb, bornGram_diagonal a b hn, bornGram_symmetric a b hn 2 3] at h2 h3
    have ⟨hc, hd⟩ := single_pair_impossible (w 2) (w 3) (bornGram a b 2 3)
      h2 h3 hcut1
    apply hnz
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have h2 : w 2 ≠ 0 := by
    intro hc
    have hd := htwo hc
    have hA := hrow 0
    have hB := hrow 1
    simp [hc, hd, bornGram_diagonal a b hn, bornGram_symmetric a b hn 0 1] at hA hB
    exact h0 (single_pair_impossible _ _ _ hA hB hcut0).1
  exact ⟨h0, h2, matched_pair_ratios _ _ _ _ h0 h2 e0 e1⟩

private theorem signedMatch_acts {w : Fin 4 → ℝ} {s t e : ℝ}
    (hs : s^2 = 1) (ht : t^2 = 1)
    (h1 : w 1 = s*w 0) (h3 : w 3 = t*w 2) (he : e = s*t) :
    signedMatch e w = s • w := by
  funext i
  fin_cases i <;> simp [signedMatch, he, h1, h3]
  · linear_combination -hs * w 0
  · linear_combination s * w 2 * ht
  · ring

private theorem dense_matches {w : Fin 4 → ℝ} {s t : ℝ}
    (h0 : w 0 ≠ 0) (h2 : w 2 ≠ 0) (hs : s^2 = 1) (ht : t^2 = 1)
    (h1 : w 1 = s*w 0) (h3 : w 3 = t*w 2) (i : Fin 4) : w i ≠ 0 := by
  have hs' : s ≠ 0 := by intro h; norm_num [h] at hs
  have ht' : t ≠ 0 := by intro h; norm_num [h] at ht
  fin_cases i
  · exact h0
  · change w 1 ≠ 0
    rw [h1]
    exact mul_ne_zero hs' h0
  · exact h2
  · change w 3 ≠ 0
    rw [h3]
    exact mul_ne_zero ht' h2

/-- Matched diagonal cofactors of actual Born matrices and strict pair
bounds supply two dense axes on a common signed matching. -/
theorem actual_born_common_signed_matching (a b : Fin 2 → Fin 4 → ℂ)
    (hn : ∀ k i, Complex.normSq (a k i) + Complex.normSq (b k i) = 1)
    (hf : ∀ k, Function.Injective (actualBloch (a k) (b k)).transpose.mulVec)
    (hcut0 : ∀ k, (bornGram (a k) (b k) 0 1)^2 < 1)
    (hcut1 : ∀ k, (bornGram (a k) (b k) 2 3)^2 < 1)
    (hc0 : ∀ k, (bornGram (a k) (b k)).adjugate 0 0 = (bornGram (a k) (b k)).adjugate 1 1)
    (hc1 : ∀ k, (bornGram (a k) (b k)).adjugate 2 2 = (bornGram (a k) (b k)).adjugate 3 3)
    (horth : axis (actualBloch (a 0) (b 0)) ⬝ᵥ axis (actualBloch (a 1) (b 1)) = 0) :
    (∀ k i, axis (actualBloch (a k) (b k)) i ≠ 0) ∧
    ∃ e s₀ s₁ : ℝ, e^2 = 1 ∧ s₀^2 = 1 ∧ s₁^2 = 1 ∧
      signedMatch e (axis (actualBloch (a 0) (b 0))) = s₀ • axis (actualBloch (a 0) (b 0)) ∧
      signedMatch e (axis (actualBloch (a 1) (b 1))) = s₁ • axis (actualBloch (a 1) (b 1)) := by
  obtain ⟨h00,h02,s₀,t₀,hs₀,ht₀,hw01,hw03⟩ :=
    physical_axis_matches (a 0) (b 0) (hn 0) (hf 0) (hcut0 0) (hcut1 0) (hc0 0) (hc1 0)
  obtain ⟨h10,h12,s₁,t₁,hs₁,ht₁,hw11,hw13⟩ :=
    physical_axis_matches (a 1) (b 1) (hn 1) (hf 1) (hcut0 1) (hcut1 1) (hc0 1) (hc1 1)
  let u := axis (actualBloch (a 0) (b 0))
  let v := axis (actualBloch (a 1) (b 1))
  change u ⬝ᵥ v = 0 at horth
  change u 1 = s₀*u 0 at hw01
  change u 3 = t₀*u 2 at hw03
  change v 1 = s₁*v 0 at hw11
  change v 3 = t₁*v 2 at hw13
  have h : u 0*v 0*(1+s₀*s₁)+u 2*v 2*(1+t₀*t₁)=0 := by
    simp only [dotProduct, Fin.sum_univ_four, hw01, hw03, hw11, hw13] at horth
    linear_combination horth
  have he := orthogonal_signed_matching _ _ _ _ s₀ t₀ s₁ t₁
    h00 h02 h10 h12 hs₀ ht₀ hs₁ ht₁ h
  refine ⟨?_, ?_⟩
  · intro k i
    fin_cases k
    · exact dense_matches h00 h02 hs₀ ht₀ hw01 hw03 i
    · exact dense_matches h10 h12 hs₁ ht₁ hw11 hw13 i
  exact ⟨s₀*t₀,s₀,s₁,by rw [mul_pow,hs₀,ht₀,one_mul],hs₀,hs₁,
    signedMatch_acts hs₀ ht₀ hw01 hw03 rfl, signedMatch_acts hs₁ ht₁ hw11 hw13 he⟩

#print axioms actual_born_common_signed_matching

end D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity
