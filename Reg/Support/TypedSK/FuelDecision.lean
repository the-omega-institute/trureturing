set_option autoImplicit false

namespace Reg.Support.TypedSK.FuelDecision

-- Match the kernel computation of Nat.ble in the fuel conditional.
private def fuelLE : @& Nat → @& Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ n, .succ m => fuelLE n m

private theorem fuelLE_eq (n m : Nat) : fuelLE n m = Nat.ble n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih m

private theorem fuelLE_reflects (n m : Nat) : (fuelLE n m).Reflects (n ≤ m) := by
  rw [fuelLE_eq]
  exact (Nat.decLe n m).reflects_decide

def fuelDecision (n m : Nat) : Decidable (n ≤ m) :=
  ⟨fuelLE n m, fuelLE_reflects n m⟩

theorem fuelDecision_eq (n m : Nat) : fuelDecision n m = Nat.decLe n m :=
  Subsingleton.elim _ _

end Reg.Support.TypedSK.FuelDecision
