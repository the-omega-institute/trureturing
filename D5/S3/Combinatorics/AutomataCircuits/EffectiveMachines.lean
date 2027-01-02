/- GID: D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AutomataCircuits/EffectiveMachines
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The primitive recursive and the recursive functions as least closed classes, and the sequences read out by machines whose step is computable in such a class. -/

module
prelude
public import OmegaMath.Computability.Recursive.ManyVariables
public import OmegaMath.Computability.Recursive.Universal
public import OmegaMath.Computability.Machine.Effective

/-! Classes of computable functions on the natural numbers, and machines with a computable step.

`PrimitiveRecursive` and `Recursive` are inductively defined classes of functions of one natural
number, where a pair of arguments is passed as one number. `RecursionClosed C` says that `C`
contains zero, the successor and the two components of a pair, and is closed under pairing,
composition and recursion. `SearchClosed C` adds the least zero `m a` of `g (a, ·)`, if `g` has one
for every `a`. Functions are compared by their values.

`PrimitiveRecursiveIn n` and `RecursiveIn n` are the classes of functions of `n` variables given by
the usual rules: zero, successor, projections, composition and primitive recursion, and for the
second class minimization of functions that have a zero for all arguments.

A coding gives every element of a type a number from which it is recovered. `Computable C c d f`
says that a function of the class `C` computes the code of `f x` from the code of `x`. A machine is
effective if its states have a coding for which the step is computable.

That `Recursive` contains exactly the functions computed by Turing machines is not proved here.
The theorems apply proofs from `Omega.Computability` and `Omega.Machine` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u

namespace D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines

open Omega Omega.Computability
open Omega.Pairing (left right)
open Omega.Computability.Arguments (entry first)

/-- The two classes are the least ones with their closure properties. A function is primitive
recursive exactly when it belongs to every class closed under recursion, and recursive exactly when
it belongs to every class closed under recursion and search. -/
theorem least_closed_classes (f : Omega.Nat → Omega.Nat) :
    Omega.And
      (Omega.Iff (PrimitiveRecursive f)
        (∀ C : (Omega.Nat → Omega.Nat) → Prop, RecursionClosed C → C f))
      (Omega.Iff (Recursive f)
        (∀ C : (Omega.Nat → Omega.Nat) → Prop, SearchClosed C → C f)) :=
  Omega.And.intro (primitiveRecursive_iff f) (recursive_iff f)

/-- The two classes are the usual ones. They contain the same functions of one variable as the
classes defined by functions of several variables. A function of `n` variables belongs to the usual
class exactly when it belongs to the class as a function of the number of its list of arguments and
depends only on the values of its arguments. -/
theorem usual_definitions_agree :
    Omega.And
      (∀ f : Omega.Nat → Omega.Nat, Omega.And
        (Omega.Iff (PrimitiveRecursive f)
          (PrimitiveRecursiveIn Omega.Nat.one (fun v => f (v first))))
        (Omega.Iff (Recursive f) (RecursiveIn Omega.Nat.one (fun v => f (v first)))))
      (∀ (n : Omega.Nat) (f : (Omega.Fin n → Omega.Nat) → Omega.Nat), Omega.And
        (Omega.Iff (PrimitiveRecursiveIn n f)
          (Omega.And (PrimitiveRecursive (fun c => f (fun i => entry c i.val)))
            (∀ v w, (∀ i, Omega.Eq (v i) (w i)) → Omega.Eq (f v) (f w))))
        (Omega.Iff (RecursiveIn n f)
          (Omega.And (Recursive (fun c => f (fun i => entry c i.val)))
            (∀ v w, (∀ i, Omega.Eq (v i) (w i)) → Omega.Eq (f v) (f w))))) :=
  Omega.And.intro
    (fun f => Omega.And.intro (primitiveRecursive_iff_one f) (recursive_iff_one f))
    (fun _ f => Omega.And.intro (primitiveRecursiveIn_iff f) (recursiveIn_iff f))

/-- Every primitive recursive function is recursive, and the inclusion is strict. The value of the
program number `e` at `x` is `Program.value e x`, where the programs are built from zero, successor,
the two components of a pair, pairing, composition and recursion. A function is primitive recursive
exactly when it is the function of some program. The function of two arguments `Program.value`, with
the pair `(e, x)` passed as one number, is recursive and not primitive recursive. -/
theorem evaluation_separates_classes :
    Omega.And (∀ f : Omega.Nat → Omega.Nat, PrimitiveRecursive f → Recursive f)
      (Omega.And
        (∀ f : Omega.Nat → Omega.Nat, Omega.Iff (PrimitiveRecursive f)
          (Omega.Exists (fun e => ∀ x, Omega.Eq (Program.value e x) (f x))))
        (Omega.And (Recursive (fun n => Program.value (left n) (right n)))
          (Omega.Not (PrimitiveRecursive (fun n => Program.value (left n) (right n)))))) :=
  Omega.And.intro (fun _ h => recursive_of_primitiveRecursive h)
    (Omega.And.intro Program.primitiveRecursive_iff_exists_program
      (Omega.And.intro Program.recursive_value Program.not_primitiveRecursive_value))

/-- The readouts of effective machines. Let `C` be closed under recursion. A sequence of possibly
missing items is the readout of a machine whose states have a coding and whose step is computable
in `C` exactly when it is computable in `C` as a function of the index, its first item is present,
and no item follows a missing one. -/
theorem effective_readouts_iff {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C)
    {O : Type u} (o : Coding O) (r : Omega.Nat → Omega.Option O) :
    Omega.Iff
      (Omega.Exists (fun S : Type => Omega.Exists (fun M : Machine O S =>
        Omega.And (M.Effective C o) (∀ k, Omega.Eq (M.readout k) (r k)))))
      (Omega.And (Computable C Coding.nat o.option r)
        (Omega.And (Omega.Not (Omega.Eq (r Omega.Nat.zero) Omega.Option.none))
          (∀ k, Omega.Eq (r k) Omega.Option.none → Omega.Eq (r k.succ) Omega.Option.none))) :=
  Machine.exists_effective_readout_iff closed r

end D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
