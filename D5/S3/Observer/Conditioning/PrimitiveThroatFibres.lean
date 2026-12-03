/- GID: D5/S3/Observer/Conditioning/PrimitiveThroatFibres
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PrimitiveThroatFibres
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact unsigned throat measurements identify a primitive pair of natural components up to swapping. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace D5.S3.Observer.Conditioning.PrimitiveThroatFibres

/-- The unsigned throat reading of two integer component magnitudes. -/
def fidelity (p : ℕ × ℕ) : ℚ :=
  1/2 + (p.1:ℚ)*p.2 / ((p.1:ℚ)^2+(p.2:ℚ)^2)

private theorem norm_pos (a b : ℕ) (h : a.Coprime b) : (0:ℚ)<(a:ℚ)^2+(b:ℚ)^2 := by
  by_cases ha : a=0
  · subst a
    have : b=1 := by simpa using h
    simp [this]
  · have : (0:ℚ)<a := by exact_mod_cast Nat.pos_of_ne_zero ha
    positivity

private theorem reduce {a b c d : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d)
    (eqn : a*d=b*c) : a=c ∧ b=d := by
  have ac : a ∣ c := hab.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_right a d)
  have ca : c ∣ a := hcd.dvd_of_dvd_mul_right (eqn ▸ dvd_mul_left c b)
  have bd : b ∣ d := hab.symm.dvd_of_dvd_mul_left (eqn.symm ▸ dvd_mul_right b c)
  have db : d ∣ b := hcd.symm.dvd_of_dvd_mul_right (eqn.symm ▸ dvd_mul_left d a)
  exact ⟨Nat.dvd_antisymm ac ca,Nat.dvd_antisymm bd db⟩

/-- The complete fibre on primitive component pairs contains only the original
ordering and its reversal, including when one component is zero. -/
theorem same_reading_iff (p q : ℕ × ℕ) (hp : p.1.Coprime p.2) (hq : q.1.Coprime q.2) :
    fidelity p = fidelity q ↔ p=q ∨ p=q.swap := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change a.Coprime b at hp
  change c.Coprime d at hq
  constructor
  · intro h
    change (1/2:ℚ)+a*b/((a:ℚ)^2+b^2)=1/2+c*d/((c:ℚ)^2+d^2) at h
    have hcross := (div_eq_div_iff (norm_pos a b hp).ne' (norm_pos c d hq).ne').mp (add_left_cancel h)
    have prod : ((a:ℚ)*d-b*c)*(a*c-b*d)=0 := by nlinarith only [hcross]
    rcases mul_eq_zero.mp prod with one | two
    · obtain ⟨ha,hb⟩ := reduce hp hq (by exact_mod_cast sub_eq_zero.mp one)
      exact Or.inl (Prod.ext ha hb)
    · obtain ⟨ha,hb⟩ := reduce hp hq.symm (by exact_mod_cast sub_eq_zero.mp two)
      exact Or.inr (Prod.ext ha hb)
  · rintro (h | h)
    · exact congrArg fidelity h
    · rw [h]
      simp [fidelity, mul_comm, add_comm]

end D5.S3.Observer.Conditioning.PrimitiveThroatFibres
