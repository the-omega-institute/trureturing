# Computable functions and effective machines

## Abstract

The least classes of functions closed under recursion and under search, their agreement with the usual definitions, and the sequences that machines with a computable step read out.

The functions take natural numbers to natural numbers, and a pair is passed as one number. recursionClosed(C) says that the class C contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion. searchClosed(C) adds the least zero m(a) of g(a, m) for every g of the class that has a zero for each a. primitive and recursive are the two inductively defined classes.

That the class recursive contains exactly the functions computed by Turing machines is not proved here.

A machine has a start and a step, which emits an item and hands over the next state or stops. Its readout at k is the item emitted at step k, and it is missing after the machine has stopped.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The two classes are the least closed ones).**

$${(\forall f, \left(\operatorname{primitive}\left(f\right) \Leftrightarrow {(\forall C, \operatorname{recursionClosed}\left(C\right) \Rightarrow \operatorname{in}\left(f, C\right))}\right) \land \left(\operatorname{recursive}\left(f\right) \Leftrightarrow {(\forall C, \operatorname{searchClosed}\left(C\right) \Rightarrow \operatorname{in}\left(f, C\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.least_closed_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement in(f, C) says that f belongs to the class C, where a class is a property of functions and functions are compared by their values.

These are Omega.Computability.primitiveRecursive_iff and recursive_iff.

**Theorem 1.2 (Agreement with the usual definitions).**

$${(\forall f, \left(\operatorname{primitive}\left(f\right) \Leftrightarrow \operatorname{primitiveIn}\left(1, \operatorname{unary}\left(f\right)\right)\right) \land \left(\operatorname{recursive}\left(f\right) \Leftrightarrow \operatorname{recursiveIn}\left(1, \operatorname{unary}\left(f\right)\right)\right))} \land {(\forall n, f, \left(\operatorname{primitiveIn}\left(n, f\right) \Leftrightarrow \left(\operatorname{primitive}\left(\operatorname{coded}\left(n, f\right)\right) \land \operatorname{extensional}\left(f\right)\right)\right) \land \left(\operatorname{recursiveIn}\left(n, f\right) \Leftrightarrow \left(\operatorname{recursive}\left(\operatorname{coded}\left(n, f\right)\right) \land \operatorname{extensional}\left(f\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.usual_definitions_agree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

primitiveIn(n) and recursiveIn(n) are the classes of functions of n variables given by zero, successor, projections, composition and primitive recursion, and for the second class by minimization of functions that have a zero for all arguments. unary(f) is f as a function of one variable. coded(n, f) sends a number c to the value of f at the first n entries of the list with the number c. extensional(f) says that f depends only on the values of its arguments.

These are Omega.Computability.primitiveRecursive_iff_one, recursive_iff_one, primitiveRecursiveIn_iff and recursiveIn_iff.

**Theorem 1.3 (Evaluation of programs is recursive and not primitive recursive).**

$$\left(\left({(\forall f, \operatorname{primitive}\left(f\right) \Rightarrow \operatorname{recursive}\left(f\right))} \land {(\forall f, \operatorname{primitive}\left(f\right) \Leftrightarrow {(\exists e, {(\forall x, \operatorname{program}\left(e, x\right) = \operatorname{f}\left(x\right))})})}\right) \land \operatorname{recursive}\left(evaluation\right)\right) \land \left(\neg \operatorname{primitive}\left(evaluation\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.evaluation_separates_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

program(e, x) is the value at x of the program with the number e. The programs are built from zero, successor, the two components of a pair, pairing, composition and recursion. The function evaluation takes the number of a pair (e, x) to program(e, x).

These are Omega.Computability.recursive_of_primitiveRecursive, Program.primitiveRecursive_iff_exists_program, Program.recursive_value and Program.not_primitiveRecursive_value.

**Theorem 1.4 (The readouts of effective machines).**

$${(\forall C, r, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left({(\exists M, \operatorname{effective}\left(C, M\right) \land {(\forall k, \operatorname{readout}\left(M, k\right) = \operatorname{r}\left(k\right))})} \Leftrightarrow \left(\left(\operatorname{computable}\left(C, r\right) \land \left(\neg \operatorname{r}\left(0\right) = missing\right)\right) \land {(\forall k, \operatorname{r}\left(k\right) = missing \Rightarrow \operatorname{r}\left(k + 1\right) = missing)}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.effective_readouts_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence r has items or the value missing. computable(C, r) says that a function of C computes the code of r(k) from k. effective(C, M) says that the states of M have a coding for which the step is computable in C.

This is Omega.Machine.exists_effective_readout_iff.

## References

- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.effective_readouts_iff`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.evaluation_separates_classes`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.least_closed_classes`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines.usual_definitions_agree`
