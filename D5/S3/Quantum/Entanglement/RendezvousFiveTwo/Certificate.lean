/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.result; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.alice_orthogonal,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.bob_orthogonal,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.certificate_margin
   digest: Integer Gram checks and rational floor-sum margin for the dimension-ten witness. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Data

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Data
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def gram (D : BasisData) (x : Slot) (a b : Dim) : ℤ :=
  ∑ i : Dim, D.entry x i a * D.entry x i b

def orthogonalAt (D : BasisData) (x : Slot) : Prop :=
  0 < D.scale x ∧
    ∀ a b : Dim, gram D x a b = if a = b then (D.scale x : ℤ)^2 else 0

instance (D : BasisData) (x : Slot) : Decidable (orthogonalAt D x) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ _ : Dim, _))

theorem alice_orthogonal (x : Slot) : orthogonalAt alice x := by
  fin_cases x <;> decide +kernel

theorem bob_orthogonal (x : Slot) : orthogonalAt bob x := by
  fin_cases x <;> decide +kernel

def intDot (x y : Slot) (a b : Dim) : ℤ :=
  ∑ i : Dim, alice.entry x i a * bob.entry y i b

def numerator (x y : Slot) (a b : Dim) : ℕ :=
  (intDot x y a b ^ 2).toNat

def denominator (x y : Slot) : ℕ :=
  10 * (alice.scale x * bob.scale y)^2

def precision : ℕ := 10^16

def floorWeight (x y : Slot) (a b : Dim) : ℕ :=
  precision * numerator x y a b / denominator x y

def rowBound (x : Slot) : ℕ :=
  ∑ k : Fin 5, ∑ j : Fin 6,
    floorWeight x (neighbor x k) (winningLabels k j).1 (winningLabels k j).2

-- Each row uses a fixed denominator, so the certificate adds only natural numbers.
private def rowTotals : Slot → ℕ :=
  ![23291731740476467, 23446770950923068, 23424203731418446, 23501859447042413, 23491166731695074, 23564754920416959, 23351585603878903, 23597206844644690, 23536149317659621, 23577331348594103, 23406211077191109, 23477680290289135, 23405315281913519, 23616633400596058, 23524021608797258, 23575484302702155]

private theorem rowBound_eq (x : Slot) : rowBound x = rowTotals x := by
  fin_cases x <;> decide +kernel

theorem certificate_margin :
    80 * 469735133247 * 10000 < ∑ x : Slot, rowBound x := by
  simp_rw [rowBound_eq]
  decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Data
