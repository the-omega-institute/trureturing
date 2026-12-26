# Checking proofs with annotated S and K

## Abstract

Typed SK terms witness Hilbert derivations of implications.

Types are freely built from atoms indexed by natural numbers and binary arrows. Equality is structural. A context is any list of types, including the empty list. A variable names a zero-based position. An absent position fails. All statements range over arbitrary contexts, terms and types of the displayed sorts.

K[A,B] has type A → B → A. S[A,B,C] has type (A → B → C) → (A → B) → A → C. Arrows associate to the right and applications to the left. Application needs a function and an argument of its exact domain type.

**Theorem 1.1 (Checking and typing coincide).**

$$\forall (\Gamma : \operatorname{List}(Ty)) (t : Term) (A : Ty), \operatorname{infer}(\Gamma, t) = \operatorname{some}(A) \iff \operatorname{HasType}(\Gamma, t, A)$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSK.infer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checker recurses on terms. Success reconstructs a typing derivation by induction on syntax. In the other direction, induction on the four typing rules recovers the same answer.

**Theorem 1.2 (Terms witness precisely the derivable formulas).**

$$\forall (\Gamma : \operatorname{List}(Ty)) (A : Ty), \operatorname{Derives}(\Gamma, A) \iff \exists (t : Term), \operatorname{infer}(\Gamma, t) = \operatorname{some}(A)$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSK.derives_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof system allows only a listed assumption, either axiom schema and modus ponens. An assumption supplies a list position and modus ponens builds an application. Conversely, forgetting positions and terms in a typing derivation gives a proof. Existence of a witness requires neither a unique proof nor a search procedure for proofs.

**Theorem 1.3 (One contraction preserves a successful answer).**

$$\forall (\Gamma : \operatorname{List}(Ty)) (t : Term) (u : Term) (A : Ty), \operatorname{Step}(t, u) \land \operatorname{infer}(\Gamma, t) = \operatorname{some}(A) \Rightarrow \operatorname{infer}(\Gamma, u) = \operatorname{some}(A)$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSK.preservation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

K x y contracts to x and S f g x contracts to f x (g x). Either side of any application may take a step. Inverting the typing rules fixes the domains at the contracted head, and induction transports the typing through the surrounding term.

**Theorem 1.4 (Equal answers rule out application).**

$$\forall (\Gamma : \operatorname{List}(Ty)) (f : Term) (x : Term), \operatorname{infer}(\Gamma, f) = \operatorname{infer}(\Gamma, x) \Rightarrow \operatorname{infer}(\Gamma, \operatorname{app}(f, x)) = \operatorname{none}$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSK.same_type_application` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If both checks fail then application fails. If both return the same type, success would identify a finite type with an arrow having that very type as domain. Descent along the left branch rules this out. This covers every self-application.

**Theorem 1.5 (One unlabelled tree has three different answers).**

$$\forall (\Gamma : \operatorname{List}(Ty)) (A : Ty), \operatorname{infer}(\Gamma, \operatorname{identity}(A)) = \operatorname{some}((A \to A)) \land (\exists (u : Term) (v : Term), (\forall (O : \operatorname{Sort}(w)) (p : Raw \to O), p(\operatorname{erase}(u)) = p(\operatorname{erase}(\operatorname{identity}(A))) \land p(\operatorname{erase}(v)) = p(\operatorname{erase}(\operatorname{identity}(A)))) \land \operatorname{infer}(\Gamma, u) = \operatorname{some}(((A \to A) \to (A \to A))) \land (A \to A) \neq ((A \to A) \to (A \to A)) \land \operatorname{infer}(\Gamma, v) = \operatorname{none})$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSK.erasure_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity at A is S[A,A → A,A] K[A,A → A] K[A,A]. Taking the identity at A → A changes the answer. Replacing only the last K of the first term by K[A,A → A] makes the argument fail its domain check. Erasure removes exactly the type labels and leaves S K K in all three cases. The same three terms work for every observation p of the erased tree, with output in any universe w. Even at fixed context such an observation cannot recover the original verdict. A machine that retains annotations or has an additional readout needs its own analysis.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSK.derives_iff`
- Truth anchor: `D5/S0/Rewriting/TypedSK.erasure_boundary`
- Truth anchor: `D5/S0/Rewriting/TypedSK.infer_iff`
- Truth anchor: `D5/S0/Rewriting/TypedSK.preservation`
- Truth anchor: `D5/S0/Rewriting/TypedSK.same_type_application`
