prelude
import OmegaInit.Data.Int
example : Omega.Int = _root_.Int := rfl
example : Omega.Nat = _root_.Nat := rfl
example {a b : Int} : a.tdiv b = a / b + if 0 ≤ a ∨ b ∣ a then 0 else b.sign := Omega.Int.tdiv_eq_ediv
example (a b : Int) : a.tmod b + a.tdiv b * b = a := Omega.Int.tmod_add_tdiv_mul a b
#guard Omega.Int.tdiv (-7) 3 == -2
#guard Omega.Int.emod (-7) 3 == 2
