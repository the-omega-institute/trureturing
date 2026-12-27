# Agreement of Schedules Without Commutation

## Abstract

Guarded rules can agree under every schedule without commuting, and programs of commuting rules compute strictly fewer functions.

For reduced guarded rules with nonzero guards, commuting pairwise forces every schedule to halt in the same state after the same firings. The converse fails. The two theorems below give small families of rules that do not commute, although all schedules agree in one respect or another, and show that dropping commutation enlarges the class of computed functions.

A state is a vector of natural numbers with one entry for each register in I and finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is an integer vector, and T_r is the map on states that fires r when it may fire and changes nothing otherwise. The rule is reduced when no register occurs in both a_r and d_r.

A word is a finite list of rule names, |w|_j counts the letter j in the word w, and run(r, w, s) is the state after applying the maps of its letters to s in order. The word is a maximal firing sequence from s when each letter is enabled at its turn and no rule is enabled at the end, and an infinite sequence of names is an infinite firing when all its finite beginnings can be fired. The number firingCount(r, s) is the smallest quotient of s(i) by d_r(i), rounded down, over the registers i of the guard.

**Theorem 1.1 (Schedules can agree although the rules do not commute).**

$$\begin{aligned}&(\exists r: \operatorname{Fin}\left(2\right) \to \operatorname{Rule}\left(\operatorname{Fin}\left(3\right)\right),\;(\forall j \in \operatorname{Fin}\left(2\right),\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j \in \operatorname{Fin}\left(2\right),\;d_{r_{j}}\neq 0) \land\\&\quad (\forall s \in \mathbb{N}^{(\operatorname{Fin}\left(3\right))},\;\neg (\exists \sigma \in (\mathbb{N} \to \operatorname{Fin}\left(2\right)),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land \exists (t: \mathbb{N}^{(\operatorname{Fin}\left(3\right))})\;(c: \operatorname{Fin}\left(2\right) \to \mathbb{N}),\\&\quad \quad \forall w \in \operatorname{List}\left(\operatorname{Fin}\left(2\right)\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Rightarrow \operatorname{run}\left(r, w, s\right)=t \land \forall j \in \operatorname{Fin}\left(2\right),\;\lvert w \rvert_{j}=c\left(j\right))\\&\quad \land \neg (\forall j, t \in \operatorname{Fin}\left(2\right),\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}}))\\&\land (\exists r: \operatorname{Fin}\left(4\right) \to \operatorname{Rule}\left(\operatorname{Fin}\left(3\right)\right),\;(\forall j \in \operatorname{Fin}\left(4\right),\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j \in \operatorname{Fin}\left(4\right),\;d_{r_{j}}\neq 0) \land\\&\quad (\forall s \in \mathbb{N}^{(\operatorname{Fin}\left(3\right))},\;\neg (\exists \sigma \in (\mathbb{N} \to \operatorname{Fin}\left(4\right)),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land\\&\quad \quad \forall w \in \operatorname{List}\left(\operatorname{Fin}\left(4\right)\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Rightarrow \left|w\right|=\sum_{j \in \operatorname{Fin}\left(4\right)} \operatorname{firingCount}\left(r_{j}, s\right))\\&\quad \land \neg (\forall j, t \in \operatorname{Fin}\left(4\right),\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ScheduleIndependence.agreement_without_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Call the three registers A, B and C. The first family consists of the rules A to B and B to C, each moving one unit. Whatever the order, everything ends in C: the first rule fires s(A) times and the second fires s(A) + s(B) times. The rules do not commute, because the first can enable the second.

The second family has the rules A to B, A to C, and two rules that remove one unit from B and from C. A unit in A takes part in two firings and a unit in B or C in one, so every maximal sequence has length 2 s(A) + s(B) + s(C). This is also the sum of the four firing counts, the value that holds for commuting rules. The first two rules compete for A, so they do not commute.

Consequently neither a common final state with common letter counts nor the expected length characterises commutation. The final state has to agree with the closed formula itself.

**Theorem 1.2 (Commuting programs compute fewer functions).**

$$\begin{aligned}&(\exists (P=(I, J, r, \operatorname{in}, e, \operatorname{out}): \operatorname{Program}\left(1\right)),\;(\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j \in J,\;d_{r_{j}}\neq 0)\\&\quad \land \operatorname{Injective}\left(r\right) \land \operatorname{Computes}\left(P, (x \mapsto x+\lfloor \frac{x}{2} \rfloor)\right))\\&\land \neg (\exists P \in \operatorname{Program}\left(1\right),\;\operatorname{Commuting}\left(P\right) \land \operatorname{Computes}\left(P, (x \mapsto x+\lfloor \frac{x}{2} \rfloor)\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ScheduleIndependence.commuting_class_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A program P consists of registers I, names J of rules r_j, an input register, constants e and an output register, and computing a function means that every schedule halts with its value in the output register. The function x + floor(x/2) is computed under every schedule by three rules on registers X, Y, Z and O: one unit of X becomes one unit of Y and one of Z, a unit of Y becomes a unit of O, and two units of Z become a unit of O.

A commuting program cannot do this. There the input register belongs to the guard of at most one rule, so the only input can occur in one quotient or as a free summand, but not in both. A constant plus b min(C, floor(x/m)) and an input plus a constant both differ from x + floor(x/2) at some x at most two, and the two kinds of remainder do not exceed x or are bounded.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/ScheduleIndependence.agreement_without_commuting`
- Truth anchor: `D5/S0/Computability/GuardedRules/ScheduleIndependence.commuting_class_strict`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
- Dependency: [D5/S0/Computability/GuardedRules/ComputedFunctions](ComputedFunctions.md)
- Dependency: [D5/S0/Computability/GuardedRules/FiringSequences](FiringSequences.md)
- Dependency: [D5/S0/Computability/GuardedRules/ReducedSchedules](ReducedSchedules.md)
