import NativeHopfGlobal
import Mathlib.Analysis.Real.Sqrt
namespace NativeHopfSign
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfCofactor NativeHopfGlobal
local notation "Q" => Quaternion ℝ
abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ
noncomputable section

def bit (q : Q) := decide (0 ≤ height q)
def magnitude (d : Data) := Real.sqrt (1 - (d.2.2.2.2 ^ 2 + d.2.1 ^ 2))
def decode (d : Data) (b : Bool) :=
  d.2.2.1 * d.2.1 - d.1 * (if b then magnitude d else -magnitude d)

theorem mag (q : Q) (h : normSq q = 1) : magnitude (five q) = |height q| := by
  have a := sphere q
  rw [h,one_pow] at a
  simp only [magnitude,five,neg_sq]
  rw [← eq_sub_of_add_eq' a,Real.sqrt_sq_eq_abs]

theorem exactRead (q : Q) (h : normSq q = 1) :
    decode (five q) (bit q) = cross (star q) := by
  have a : (if bit q then magnitude (five q) else -magnitude (five q)) = height q := by
    rw [mag q h]
    by_cases b : 0 ≤ height q
    · simp [bit,b,abs_of_nonneg b]
    · simp [bit,b,abs_of_neg (lt_of_not_ge b)]
  unfold decode
  rw [a]
  have e : (five q).2.2.1 * (five q).2.1 - (five q).1 * height q =
      normSq q * cross (star q) := by
    simp [five,cross,H,axis,height,normSq_def']
    ring
  rw [e,h,one_mul]

theorem necessary : ¬ ∃ f : Data → ℝ, ∀ q : Q, normSq q = 1 →
    f (five q) = cross (star q) := by
  rintro ⟨f,h⟩
  obtain ⟨p,q,hp,hq,e,a,b⟩ := ambiguity
  have t := h p hp
  rw [e,h q hq,a,b] at t
  norm_num at t

#print axioms exactRead
#print axioms necessary
end
end NativeHopfSign
