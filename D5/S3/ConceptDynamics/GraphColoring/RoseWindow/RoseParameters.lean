/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseParameters
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseActions

namespace Rozman

def q (t : ℕ) (ε : ℤ) : ZMod (N t) := (6 * ε * (t : ℤ) : ℤ)
def a (t : ℕ) (ε : ℤ) : ZMod (N t) := -q t ε - 2
def s (t : ℕ) (ε : ℤ) : ZMod (N t) := 1 - q t ε
def b (t : ℕ) : ZMod (N t) := (3 * (t : ℤ)^2 - 1 : ℤ)

theorem q_mod24 {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    index24 t (q t ε) = 6 := by
  unfold q
  rw [map_intCast, show (6 : ZMod 24) = ((6 : ℤ) : ZMod 24) by decide,
    ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hc.dvd
  exact ⟨k, by push_cast; linear_combination 6 * hk⟩

theorem a_mod24 {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    index24 t (a t ε) = 16 := by
  simp only [a, map_sub, map_neg, map_ofNat, q_mod24 hc]
  decide

theorem s_mod24 {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    index24 t (s t ε) = 19 := by
  simp only [s, map_sub, map_one, q_mod24 hc]
  decide

theorem q_four (t : ℕ) (ε : ℤ) : 4 * q t ε = 0 := by
  have hn : ((N t : ℕ) : ZMod (N t)) = 0 := ZMod.natCast_self _
  unfold q N at *
  push_cast at *
  linear_combination (ε : ZMod (24 * t)) * hn

theorem q_square {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    q t ε ^ 2 = 2 * q t ε := by
  have h6 : 6 * ε * (t : ℤ) - 2 ≡ 0 [ZMOD 4] := by
    change (6 * ε * (t : ℤ) - 2) % 4 = 0
    change (ε * (t : ℤ)) % 4 = 1 at hc
    rw [show 6 * ε * (t : ℤ) = 6 * (ε * (t : ℤ)) by ring]
    omega
  obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp h6
  have e : (6 * ε * (t : ℤ)) ^ 2 - 2 * (6 * ε * (t : ℤ)) =
      (N t : ℤ) * (ε * k) := by
    unfold N
    push_cast
    linear_combination (6 * ε * (t : ℤ)) * hk
  have he := congrArg (fun z : ℤ => (z : ZMod (N t))) e
  push_cast at he
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at he
  simpa [q] using he

theorem s_square {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    s t ε * s t ε = 1 := by
  unfold s
  linear_combination q_square hc

theorem s_mul_a {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    s t ε * a t ε = a t ε := by
  unfold s a
  linear_combination q_square hc + q_four t ε

theorem b_mod24 {t : ℕ} (ho : Odd t) : index24 t (b t) = 2 := by
  obtain ⟨k, hk⟩ := ho
  have ht : ((t : ℤ) % 8 = 1 ∨ (t : ℤ) % 8 = 3 ∨
      (t : ℤ) % 8 = 5 ∨ (t : ℤ) % 8 = 7) := by omega
  unfold b
  rw [map_intCast, show (2 : ZMod 24) = ((2 : ℤ) : ZMod 24) by decide,
    ZMod.intCast_eq_intCast_iff']
  have hs : ((t : ℤ)^2) % 8 = 1 := by
    rw [pow_two, Int.mul_emod]
    rcases ht with h | h | h | h <;> rw [h] <;> decide
  rw [show 3 * (t : ℤ)^2 - 1 = 3 * ((t : ℤ)^2 - 1) + 2 by ring]
  have hd : (8 : ℤ) ∣ (t : ℤ)^2 - 1 := by omega
  rcases hd with ⟨j, hj⟩
  rw [hj]
  omega

theorem b_equation {t : ℕ} {ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    (1 + s t ε) * b t = a t ε := by
  let x : ℤ := ε * t
  have hx : x % 4 = 1 := hc
  have ht : (t : ℤ)^2 = x^2 := by rcases he with h | h <;> simp [x, h]
  have hd : (4 : ℤ) ∣ 2 + x * (1 - 3*x) := by
    rw [show 2 + x * (1 - 3*x) = (1-x)*(3*x+2) by ring]
    exact dvd_mul_of_dvd_left (by omega) _
  obtain ⟨k, hk⟩ := hd
  have h : (1 + (1 - 6*x)) * (3*(t : ℤ)^2-1) - (-6*x-2) =
      (N t : ℤ) * (ε*k) := by
    rw [ht]
    have hh : (t : ℤ) * ε = x := by simp [x, mul_comm]
    unfold N
    push_cast
    linear_combination 6*x*hk - 24*k*hh
  have hh := congrArg (fun z : ℤ => (z : ZMod (N t))) h
  push_cast at hh
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hh
  simpa [x, a, s, b, q, mul_assoc] using hh

theorem paper_to_odd_parameter {m : ℕ} {ε : ℤ}
    (he : ε = 1 ∨ ε = -1) (hm : (m : ℤ) ≡ 2*ε [ZMOD 8]) :
    ∃ t : ℕ, m = 2*t ∧ Odd t ∧ ε * (t : ℤ) ≡ 1 [ZMOD 4] := by
  change (m : ℤ) % 8 = (2*ε) % 8 at hm
  refine ⟨m/2, ?_, ?_, ?_⟩
  · rcases he with h | h <;> rw [h] at hm <;> omega
  · rcases he with h | h <;> rw [h] at hm <;> exact ⟨m/4, by omega⟩
  · change (ε * ((m / 2 : ℕ) : ℤ)) % 4 = 1
    rcases he with h | h <;> rw [h] at hm ⊢ <;> omega

end Rozman
