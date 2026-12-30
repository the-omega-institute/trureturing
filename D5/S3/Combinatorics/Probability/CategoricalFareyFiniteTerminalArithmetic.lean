/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic
   mirror-E: none(waiver:finite-terminal-height-certificate)
   anchors: []
   utility: none
   digest: Kernel-reduced finite terminal height thresholds for determinant caps 36 to 200. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyFiniteScaleBridge
set_option autoImplicit false
namespace D5.S3.Combinatorics.Probability.CategoricalFareyFiniteTerminalArithmetic
open D5.S3.Combinatorics.Probability.CategoricalFareyFiniteScaleBridge

private def coinQuad (w : ℕ) : ℤ := ((w:ℤ)-1)*((w:ℤ)-2)

private def ArithmeticCertificate (U j T : ℕ) : Prop :=
  (∀ w : Fin (U+1),0<w.val→w.val*w.val/2-w.val+1≤T) ∧
  ((j+1:ℤ)*(U/2:ℕ)+2*coinQuad (U/2)-1≤(T:ℤ)) ∧
  (∀ h : Fin (U+1),3≤h.val→
    (j+1:ℤ)*(h.val:ℤ)*(U/h.val:ℕ)+(h.val:ℤ)*(coinQuad (U/h.val)-1)≤(T:ℤ)) ∧
  U<2^(j+1)

local instance (U j T : ℕ) : Decidable (ArithmeticCertificate U j T) := by
  unfold ArithmeticCertificate coinQuad
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert39 : ArithmeticCertificate 39 5 725 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert43 : ArithmeticCertificate 43 5 885 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert47 : ArithmeticCertificate 47 5 1061 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert53 : ArithmeticCertificate 53 5 1355 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert61 : ArithmeticCertificate 61 5 1803 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert71 : ArithmeticCertificate 71 6 2488 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert85 : ArithmeticCertificate 85 6 3573 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert99 : ArithmeticCertificate 99 6 4854 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert119 : ArithmeticCertificate 119 6 7024 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert147 : ArithmeticCertificate 147 7 10807 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert181 : ArithmeticCertificate 181 7 16383 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert200 : ArithmeticCertificate 200 7 20203 := by decide

private theorem quad_mono (w v : ℕ) (hp : 0<w) (hle : w≤v) : coinQuad w≤coinQuad v := by
  unfold coinQuad
  have hw : (1:ℤ)≤w := by exact_mod_cast hp
  have hv : (w:ℤ)≤v := by exact_mod_cast hle
  by_cases h : w=1
  · rw [h]
    push_cast
    have hvp : (1:ℤ)≤v := hw.trans hv
    by_cases h' : v=1
    · simp [h']
    · have hv2 : (2:ℤ)≤v := by exact_mod_cast (show 2≤v by omega)
      nlinarith
  · have hw2 : (2:ℤ)≤w := by exact_mod_cast (show 2≤w by omega)
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)

private theorem certificate_bounds {U j T : ℕ} (hc : ArithmeticCertificate U j T)
    (B k h w m : ℕ) (hBU : B≤U) (hdim : 2^k≤B)
    (hh : 0<h) (hw : 0<w) (hcap : h*w≤B) (hm : T≤m) :
    (h=1→w*w/2-w+1≤m) ∧
    (h=2→(k+1:ℤ)*(w:ℤ)+2*coinQuad w-1≤(m:ℤ)) ∧
    (3≤h→(k+1:ℤ)*(h:ℤ)*(w:ℤ)+(h:ℤ)*(coinQuad w-1)≤(m:ℤ)) := by
  have hj : k≤j := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by omega : 0<2) (show j+1≤k by omega)
    exact (not_le_of_gt hc.2.2.2) (hp.trans (hdim.trans hBU))
  have hcap' := hcap.trans hBU
  have hwU : w≤U := by
    have H := Nat.mul_le_mul_right w (show 1≤h by omega)
    simpa using H.trans hcap'
  have hhU : h≤U := by
    have H := Nat.mul_le_mul_left h (show 1≤w by omega)
    simpa using H.trans hcap'
  have hkZ : (k+1:ℤ)≤(j+1:ℤ) := by exact_mod_cast (Nat.succ_le_succ hj)
  have hKN : 0≤(k+1:ℤ) := by positivity
  have hJN : 0≤(j+1:ℤ) := by positivity
  have hWdiv : w≤U/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa [mul_comm] using hcap')
  have hWZ : (0:ℤ)≤w := by positivity
  have hmZ : (T:ℤ)≤m := by exact_mod_cast hm
  refine ⟨fun _=>?_,fun h2=>?_,fun h3=>?_⟩
  · exact (hc.1 ⟨w,by omega⟩ hw).trans hm
  · have hW2 : w≤U/2 := by simpa [h2] using hWdiv
    have hQ := quad_mono w (U/2) hw hW2
    have hW2Z : (w:ℤ)≤(U/2:ℕ) := by exact_mod_cast hW2
    have H := mul_le_mul hkZ hW2Z hWZ hJN
    linarith [hc.2.1]
  · have hQ := quad_mono w (U/h) hw hWdiv
    have hWdivZ : (w:ℤ)≤(U/h:ℕ) := by exact_mod_cast hWdiv
    have hHZ : 0≤(h:ℤ) := by positivity
    have H := mul_le_mul hkZ hWdivZ hWZ hJN
    have H' := mul_le_mul_of_nonneg_left H hHZ
    have H'' := mul_le_mul_of_nonneg_left hQ hHZ
    have hc' := hc.2.2.1 ⟨h,by omega⟩ h3
    change (j+1:ℤ)*(h:ℤ)*(U/h:ℕ)+(h:ℤ)*(coinQuad (U/h)-1)≤(T:ℤ) at hc'
    nlinarith


/-- Exact finite upper threshold certificate for the actual twelve groups
of the consecutive Farey lower-bound producer. No separate group data. -/
private theorem certificate_for_B (B : ℕ) :
    ArithmeticCertificate (bridgeUpper B) (bridgeDim B) (bridgeThreshold B) := by
  by_cases h39 : B≤39
  · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_pos h39] using cert39
  ·
    by_cases h43 : B≤43
    · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_pos h43] using cert43
    ·
      by_cases h47 : B≤47
      · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_pos h47] using cert47
      ·
        by_cases h53 : B≤53
        · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_pos h53] using cert53
        ·
          by_cases h61 : B≤61
          · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_pos h61] using cert61
          ·
            by_cases h71 : B≤71
            · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_pos h71] using cert71
            ·
              by_cases h85 : B≤85
              · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_pos h85] using cert85
              ·
                by_cases h99 : B≤99
                · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_pos h99] using cert99
                ·
                  by_cases h119 : B≤119
                  · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_pos h119] using cert119
                  ·
                    by_cases h147 : B≤147
                    · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_pos h147] using cert147
                    ·
                      by_cases h181 : B≤181
                      · simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_neg h147,if_pos h181] using cert181
                      ·
                        simpa only [bridgeUpper,bridgeDim,bridgeThreshold,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_neg h147,if_neg h181] using cert200

/-- The checked finite threshold dominates all actual normalized terminal
height branches for determinant caps 36 through 200. The power bound
supplies the dimension limit; h times W is bounded by the actual cap.
No simplex denominators, dimensions or h values are enumerated in the
geometric model: only the explicit finite integer upper certificates. -/
theorem finite_bridge_terminal_arithmetic (B k h W m : ℕ)
    (_hB : 36≤B) (hB' : B≤200) (hdim : 2^k≤B)
    (hh : 0<h) (hW : 0<W) (hcap : h*W≤B) (hm : bridgeThreshold B≤m) :
    (h=1→W*W/2-W+1≤m) ∧
    (h=2→(k+1:ℤ)*(h:ℤ)*(W:ℤ)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤(m:ℤ)) ∧
    (3≤h→(k+1:ℤ)*(h:ℤ)*(W:ℤ)+(h:ℤ)*((((W:ℤ)-1)*((W:ℤ)-2))-1)≤(m:ℤ)) := by
  have hBU : B≤bridgeUpper B := by
    by_cases h39 : B≤39
    · simpa only [bridgeUpper,if_pos h39] using h39
    ·
      by_cases h43 : B≤43
      · simpa only [bridgeUpper,if_neg h39,if_pos h43] using h43
      ·
        by_cases h47 : B≤47
        · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_pos h47] using h47
        ·
          by_cases h53 : B≤53
          · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_pos h53] using h53
          ·
            by_cases h61 : B≤61
            · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_pos h61] using h61
            ·
              by_cases h71 : B≤71
              · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_pos h71] using h71
              ·
                by_cases h85 : B≤85
                · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_pos h85] using h85
                ·
                  by_cases h99 : B≤99
                  · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_pos h99] using h99
                  ·
                    by_cases h119 : B≤119
                    · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_pos h119] using h119
                    ·
                      by_cases h147 : B≤147
                      · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_pos h147] using h147
                      ·
                        by_cases h181 : B≤181
                        · simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_neg h147,if_pos h181] using h181
                        ·
                          simpa only [bridgeUpper,if_neg h39,if_neg h43,if_neg h47,if_neg h53,if_neg h61,if_neg h71,if_neg h85,if_neg h99,if_neg h119,if_neg h147,if_neg h181] using hB'
  obtain ⟨h₁,h₂,h₃⟩ := certificate_bounds (certificate_for_B B) B k h W m hBU hdim hh hW hcap hm
  refine ⟨h₁,fun he=>?_,h₃⟩
  rw [he]
  have H : (k+1:ℤ)*(2:ℤ)*(W:ℤ)/2=(k+1:ℤ)*(W:ℤ) := by
    rw [show (k+1:ℤ)*(2:ℤ)*(W:ℤ)=((k+1:ℤ)*(W:ℤ))*2 by ring]
    omega
  change (k+1:ℤ)*(2:ℤ)*(W:ℤ)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤(m:ℤ)
  rw [H]
  simpa [coinQuad,mul_assoc] using h₂ he

#print axioms finite_bridge_terminal_arithmetic
end D5.S3.Combinatorics.Probability.CategoricalFareyFiniteTerminalArithmetic
