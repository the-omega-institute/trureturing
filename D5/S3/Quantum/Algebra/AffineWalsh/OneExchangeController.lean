/- GID: D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/OneExchangeController
   mirror-E: none(waiver:fixed-word-controller)
   anchors: []
   utility: none
   digest: The six-state instruction words require exactly one shared exchange of axes zero and one. -/

import D5.S0.Computability.WordNetwork.Simulation
import D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition

namespace D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController

open D5.S0.Computability.WordNetwork
open FiniteAffine HalfwordControl PackedWordXor AxisTermLocality XorFromComposition

private def stateInput (q : Fin 6) : Affine :=
  affineCode.symm (Fin.castLE (by decide) q)

private def symbolInput (s : Fin 4) : Affine :=
  affineCode.symm (Fin.castLE (by decide) s)

def inputs (q : Fin 6) (s : Fin 4) (slot : Bool) : Affine :=
  if slot then symbolInput s else stateInput q

/-- Either output alone requires communication between axes. -/
theorem no_local_output (t : WordTerm Bool) (tag : Bool) :
    ¬ ∀ (q : Fin 6) (s : Fin 4), t.eval (inputs q s) =
      affineCode.symm (if tag then
        (((compile biTagReference (by decide)).wordTable.get q).get s).2
      else
        (((compile biTagReference (by decide)).wordTable.get q).get s).1) := by
  intro law
  cases tag
  · have same := t.eval_axis_congr 0 (inputs 0 0) (inputs 4 0) (by intro i; cases i <;> rfl)
    rw [law 0 0, law 4 0] at same
    have state00 : (axisPair 0 (affineCode.symm (if false then
        (((compile biTagReference (by decide)).wordTable.get 0).get 0).2
      else
        (((compile biTagReference (by decide)).wordTable.get 0).get 0).1))).2 = 0 := by
      decide +kernel
    have state40 : (axisPair 0 (affineCode.symm (if false then
        (((compile biTagReference (by decide)).wordTable.get 4).get 0).2
      else
        (((compile biTagReference (by decide)).wordTable.get 4).get 0).1))).2 = 2 := by
      decide +kernel
    have conflict : (0 : Fin 4) = 2 := by
      calc
        (0 : Fin 4) = _ := state00.symm
        _ = _ := congrArg Prod.snd same
        _ = 2 := state40
    exact (by decide : (0 : Fin 4) ≠ 2) conflict
  · have same := t.eval_axis_congr 1 (inputs 0 0) (inputs 0 3) (by intro i; cases i <;> rfl)
    rw [law 0 0, law 0 3] at same
    have tag00 : (axisPair 1 (affineCode.symm (if true then
        (((compile biTagReference (by decide)).wordTable.get 0).get 0).2
      else
        (((compile biTagReference (by decide)).wordTable.get 0).get 0).1))).2 = 1 := by
      decide +kernel
    have tag03 : (axisPair 1 (affineCode.symm (if true then
        (((compile biTagReference (by decide)).wordTable.get 0).get 3).2
      else
        (((compile biTagReference (by decide)).wordTable.get 0).get 3).1))).2 = 2 := by
      decide +kernel
    have conflict : (1 : Fin 4) = 2 := by
      calc
        (1 : Fin 4) = _ := tag00.symm
        _ = _ := congrArg Prod.snd same
        _ = 2 := tag03
    exact (by decide : (1 : Fin 4) ≠ 2) conflict

private def lift (a : Affine) : Affine :=
  swap (comp oneTranslation (swap a))

/-- The lifted symbol feeds both the packing gate and the reconstruction of the symbol. -/
def routed (q s : Affine) : Affine × Affine :=
  let raised := lift s
  let z := exchangeFirstTwo (comp raised (swap q))
  (raised, z)

/-- On ordinary words the single exchanged input is exactly the packed XOR. -/
theorem routed_eq (q s : Cell) :
    routed (constant q) (constant s) =
      (⟨(1, 1, 1), s⟩, exchangeFirstTwo (wordXor (swap (constant q)) (constant s))) := by
  have unit : ∀ d : Fin 4, fieldMul 1 d = d := by decide +kernel
  have left : ∀ d : Fin 4, fieldAdd 0 d = d := by decide +kernel
  have right : ∀ d : Fin 4, fieldAdd d 0 = d := by decide +kernel
  rcases q with ⟨a, b, c⟩
  rcases s with ⟨i, j, k⟩
  simp only [routed, lift, oneTranslation, swap, comp, constant, wordXor, mulCell, addCell,
    unit, left, right]

/-- The fourth coefficient has already been multiplied by the symbol. -/
private def cubic (y : Affine) (a b c : Fin 64) (tail : Affine) : Affine :=
  comp ⟨(1, 1, 1), cellCode.symm a⟩
    (comp y (comp ⟨(1, 1, 1), cellCode.symm b⟩
      (comp y (comp ⟨(1, 1, 1), cellCode.symm c⟩ tail))))

private def combine (factor value offset : Affine) : Affine :=
  comp (lift (comp factor value)) offset

/-- One straight-line program with two outputs. All coefficients are fixed word literals. -/
def controlWords (q : Fin 6) (s : Fin 4) : Word × Word :=
  let state := stateInput q
  let pair := routed state (symbolInput s)
  let z := pair.2
  let zero := affineCode.symm 0
  -- The lower half of r has the state digits in reverse order.
  let r := comp (swap z) zero
  let y := swap (comp pair.1 (comp z zero))
  -- These two multipliers retain just axis zero and axis one, respectively.
  let lo := affineCode.symm 64
  let hi := affineCode.symm 256
  let x := swap (comp (lift (comp lo state)) (comp hi r))
  let h := swap (comp (lift (comp hi state)) (comp lo r))
  -- On both axes x, h and y now scale by the low state digit, high state digit and symbol.
  -- For each output the polynomial is P0 + x(P1 + x(P2 + xP3)) + h(P4 + xP5).
  let y0 := comp y zero
  let a3 := cubic y 2 13 9 y0
  let a2 := cubic y 11 6 13 (comp y (affineCode.symm 11))
  let a32 := combine x a3 a2
  let a1 := cubic y 13 10 5 (comp y (affineCode.symm 14))
  let a321 := combine x a32 a1
  let a0 := cubic y 0 2 3 (comp y (affineCode.symm 1))
  let a3210 := combine x a321 a0
  let a5 := cubic y 6 5 7 (comp y (affineCode.symm 4))
  let y7 := comp y (affineCode.symm 7)
  let a4 := cubic y 2 0 0 y7
  let next := combine h (combine x a5 a4) a3210
  -- Reuse the leading products with coefficients zero, seven and thirteen across cubics.
  let y13 := comp y (affineCode.symm 13)
  let b3 := cubic y 2 4 8 y13
  let b2 := cubic y 7 1 3 y0
  let b32 := combine x b3 b2
  let b1 := cubic y 8 3 2 (comp y (affineCode.symm 3))
  let b321 := combine x b32 b1
  let b0 := cubic y 7 5 8 (comp y (affineCode.symm 12))
  let b3210 := combine x b321 b0
  let b5 := cubic y 5 4 10 y7
  let b4 := cubic y 2 13 14 y13
  let tag := combine h (combine x b5 b4) b3210
  (affineCode next, affineCode tag)

/-- Both full words agree with the compiled instruction, including the true halt. -/
theorem controlWords_eq_table (q : Fin 6) (s : Fin 4) :
    controlWords q s = ((compile biTagReference (by decide)).wordTable.get q).get s := by
  fin_cases q <;> fin_cases s <;> decide +kernel

end D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
