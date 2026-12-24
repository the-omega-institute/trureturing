/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesField
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesField
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.endpointRanks; instance=D5/S3/Combinatorics/Matroids/Spikes/MoralesField.field
   digest: Bit-polynomial arithmetic constructs the sixteen-element field. -/

import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card

namespace Morales

/-- Polynomial bit strings in the basis `1,z,z²,z³`. -/
def F16 := Fin 16
deriving DecidableEq, Fintype

namespace F16

def code (a : F16) : ℕ := (a : Fin 16).val

def bits (n : ℕ) : F16 := Fin.ofNat 16 n

instance : Zero F16 := ⟨bits 0⟩
instance : One F16 := ⟨bits 1⟩
instance : Add F16 := ⟨fun a b => bits (a.code ^^^ b.code)⟩
instance : Neg F16 := ⟨id⟩

/-- Multiply by `z` and reduce by the bit polynomial 10011. -/
def xtime (a : ℕ) : ℕ := if a.testBit 3 then (a <<< 1) ^^^ 19 else a <<< 1

def polynomialMul (a b : ℕ) : ℕ :=
  let a₁ := xtime a
  let a₂ := xtime a₁
  let a₃ := xtime a₂
  (if b.testBit 0 then a else 0) ^^^ (if b.testBit 1 then a₁ else 0) ^^^
    (if b.testBit 2 then a₂ else 0) ^^^ (if b.testBit 3 then a₃ else 0)

instance : Mul F16 := ⟨fun a b => bits (polynomialMul a.code b.code)⟩

def elems : List F16 := List.finRange 16

theorem mem_elems (x : F16) : x ∈ elems := List.mem_finRange x

instance : Inv F16 := ⟨fun a => (elems.find? (fun b => decide (a * b = 1))).getD 0⟩

private theorem check1 {p : F16 → Prop} [∀ a, Decidable (p a)]
    (h : elems.all (fun a => decide (p a)) = true) (a : F16) : p a :=
  of_decide_eq_true (List.all_eq_true.mp h a (mem_elems a))

private theorem check2 {p : F16 → F16 → Prop} [∀ a b, Decidable (p a b)]
    (h : elems.all (fun a => elems.all (fun b => decide (p a b))) = true)
    (a b : F16) : p a b :=
  check1 (List.all_eq_true.mp h a (mem_elems a)) b

private theorem check3 {p : F16 → F16 → F16 → Prop} [∀ a b c, Decidable (p a b c)]
    (h : elems.all (fun a => elems.all (fun b => elems.all (fun c => decide (p a b c)))) = true)
    (a b c : F16) : p a b c :=
  check2 (List.all_eq_true.mp h a (mem_elems a)) b c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
instance field : Field F16 :=
  Field.ofMinimalAxioms F16
    (check3 (p := fun a b c => a + b + c = a + (b + c)) rfl)
    (check1 (p := fun a => 0 + a = a) rfl)
    (check1 (p := fun a => -a + a = 0) rfl)
    (check3 (p := fun a b c => a * b * c = a * (b * c)) rfl)
    (check2 (p := fun a b => a * b = b * a) rfl)
    (check1 (p := fun a => 1 * a = a) rfl)
    (check1 (p := fun a => a ≠ 0 → a * a⁻¹ = 1) rfl)
    rfl
    (check3 (p := fun a b c => a * (b + c) = a * b + a * c) rfl)
    ⟨0, 1, by decide +kernel⟩

theorem card : Fintype.card F16 = 16 := Fintype.card_fin 16

end F16
end Morales
