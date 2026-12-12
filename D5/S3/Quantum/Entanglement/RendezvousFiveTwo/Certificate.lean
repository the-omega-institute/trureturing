/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer Gram and floor-sum expressions for the dimension-ten witness. -/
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


end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Data
