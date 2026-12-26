# A Characterisation of Commuting Families

## Abstract

For reduced guarded rules, the closed formula for the final state is right from every initial state only when the rules commute pairwise.

A family of guarded rules that commute pairwise has a closed formula for its final state: add the displacement of each rule j exactly k_j times, where k_j is the smallest quotient of s(i) by d_j(i), rounded down, over the registers i of its guard. The first theorem below shows that the formula is not merely a consequence of commutation. If it is right for every initial state, the rules commute. The second theorem starts from the numbers k_j instead and does not assume that the rules are reduced.

A state is a vector of natural numbers with one entry for each register in I and finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is an integer vector, and T_r is the map on states that fires r when it may fire and changes nothing otherwise. The rule is reduced when no register occurs in both a_r and d_r.

A word is a finite list of rule names, |w|_j counts the letter j in the word w, and run(r, w, s) is the state after applying the maps of its letters to s in order. The word is a maximal firing sequence from s when each letter is enabled at its turn and no rule is enabled at the end, and an infinite sequence of names is an infinite firing when all its finite beginnings can be fired. The number firingCount(r, s) is the smallest quotient of s(i) by d_r(i), rounded down, over the registers i of the guard.

**Theorem 1.1 (Five equivalent descriptions of commuting families).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))[\operatorname{DecidableEq}\left(J\right)],\\&\quad (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \Rightarrow\\&\text{ the following are equivalent}:\\&(1)\quad (\forall j \in J,\;d_{r_{j}}\neq 0) \land (\forall j, t \in J,\;j\neq t \Rightarrow \forall i \in I,\;\neg (d_{r_{j}}\left(i\right)\neq 0 \land d_{r_{t}}\left(i\right)\neq 0)) \land\\&\quad \quad (\forall j, t \in J,\;\forall i \in I,\;\neg (d_{r_{j}}\left(i\right)\neq 0 \land a_{r_{t}}\left(i\right)\neq 0))\\&(2)\quad (\forall j \in J,\;d_{r_{j}}\neq 0) \land \operatorname{Injective}\left(r\right) \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\\&(3)\quad \forall (s: \mathbb{N}^{(I)}),\;\neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land\\&\quad \quad \forall (w: \operatorname{List}\left(J\right)),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Leftrightarrow \forall j \in J,\;\lvert w \rvert_{j}=\operatorname{firingCount}\left(r_{j}, s\right)\\&(4)\quad \forall (s: \mathbb{N}^{(I)}),\;\{j \mid \operatorname{firingCount}\left(r_{j}, s\right)\neq 0\}\text{ is finite} \land \neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land\\&\quad \quad \forall (w: \operatorname{List}\left(J\right)),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Rightarrow \forall i \in I,\;(\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=\operatorname{finalState}\left(r, s\right)\left(i\right)\\&(5)\quad \forall (s: \mathbb{N}^{(I)}),\;\{j \mid \operatorname{firingCount}\left(r_{j}, s\right)\neq 0\}\text{ is finite} \land (\forall i \in I,\;0\leq \operatorname{finalState}\left(r, s\right)\left(i\right)) \land\\&\quad \quad \forall j \in J,\;\neg (\forall i \in I,\;(d_{r_{j}}\left(i\right): \mathbb{Z})\leq \operatorname{finalState}\left(r, s\right)\left(i\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ScheduleCharacterisation.commuting_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All rules are assumed reduced. The family may be infinite and may list a rule more than once. The first condition speaks only about supports, the second about maps. The third says that every schedule halts after firing each rule j exactly k_j times. The fourth says that every schedule halts in the state given by the formula, and the fifth that the formula always gives a state in which nothing can fire.

The step from the fifth condition to the first is the substantial one. A rule with zero guard is enabled at every nonnegative vector, so all guards are nonzero. Suppose that two guards share a register, and choose such a pair with the smallest union of guards. For a suitable state with just enough supply for the pair, the formula charges the shared supply once for each rule and becomes negative, or it leaves a rule enabled. Hence the guards are disjoint. If now the numerator of a rule j meets the guard of a rule t at a register i, start with many copies of the guard of j and enough supply for t everywhere except at i. Only j has a positive firing count, and its firings refill i, so the formula gives a state in which t is enabled.

The fourth and fifth conditions ask that only finitely many k_j are nonzero, so that the formula is a finite sum. This is automatic for a finite family.

The rules have to be reduced. Let one rule require a unit of A and return it, and let a second rule remove a unit of A. They are different and commute, because the first changes no state. Both firing counts equal s(A), so F(s) = 0 at A, where neither rule is enabled. Hence the second and fifth conditions hold. The guards share A, so the first condition fails, and the first rule can fire for ever, so the third and fourth fail. This example was checked by hand and is not compiled in Lean. It is not decided here whether the fourth condition alone forces the rules to be reduced.

**Theorem 1.2 (The firing counts are right only for commuting reduced rules).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})[\operatorname{DecidableEq}\left(J\right)](r: J \to \operatorname{Rule}\left(I\right)),\\&\quad (\forall (s: \mathbb{N}^{(I)}),\;\neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land\\&\quad \quad \forall (w: \operatorname{List}\left(J\right)),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Leftrightarrow \forall j \in J,\;\lvert w \rvert_{j}=\operatorname{firingCount}\left(r_{j}, s\right))\\&\quad \Leftrightarrow (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j \in J,\;d_{r_{j}}\neq 0) \land \operatorname{Injective}\left(r\right)\\&\quad \quad \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ScheduleCharacterisation.letter_counts_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the equivalence of the third and second conditions for a family of arbitrary guarded rules, with the assumption that they are reduced turned into a conclusion.

Suppose that the maximal firing sequences are the words given by the firing counts. No guard is zero, since a rule with zero guard is enabled for ever and every schedule halts. To see that rule j is reduced, start from the state d_j + max(d_j - a_j, 0). There j can fire twice in a row, and some maximal firing sequence begins with these two firings. So the firing count of j is at least two, which means that 2 d_j is at most d_j + max(d_j - a_j, 0) at every register. Hence a_j vanishes wherever d_j does not.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/ScheduleCharacterisation.commuting_tfae`
- Truth anchor: `D5/S0/Computability/GuardedRules/ScheduleCharacterisation.letter_counts_iff`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
- Dependency: [D5/S0/Computability/GuardedRules/FiringSequences](FiringSequences.md)
- Dependency: [D5/S0/Computability/GuardedRules/ReducedSchedules](ReducedSchedules.md)
