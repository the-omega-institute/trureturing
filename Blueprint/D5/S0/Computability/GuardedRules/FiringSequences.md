# Firing Sequences of Commuting Rules

## Abstract

The capacities of the single rules determine which words can fire exactly when no rule can affect the guard of another, and then they determine all maximal firing sequences.

A guarded rule (a, d) may fire at a state s when d is at most s at every register; firing replaces s by s - d + a. Given a family of rules, a schedule chooses which enabled rule fires next. A word lists the names of the rules in the order in which they fire, and |w|_j denotes the number of times the letter j occurs in the word w.

A state is a vector of natural numbers with one entry for each register in I and finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is an integer vector, and T_r is the map on states that fires r when it may fire and changes nothing otherwise.

Suppose that at every register changed by a rule j the guard of every other rule is at most both a_j and d_j. Then no rule can enable or disable another. Each rule has its own supply of firings, fixed by the initial state, and a schedule only decides how these firings are interleaved. By the commutation criterion for two guarded rules, a family with nonzero and pairwise different displacements has this property exactly when the maps of its rules commute pairwise.

**Definition 1.1 (Firable words).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{Firable}\left(r, [], s\right)\\&\quad \land \forall j \in J,\;\forall w \in \operatorname{List}\left(J\right),\;\operatorname{Firable}\left(r, j w, s\right) \Leftrightarrow d_{r_{j}}\leq s \land \operatorname{Firable}\left(r, w, T_{r_{j}}\left(s\right)\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.Firable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here [] is the empty word, and j w is the word that starts with the letter j and continues with w. Each letter must be enabled at the moment when it is reached.

**Definition 1.2 (The state after a word).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{run}\left(r, [], s\right)=s\\&\quad \land \forall j \in J,\;\forall w \in \operatorname{List}\left(J\right),\;\operatorname{run}\left(r, j w, s\right)=\operatorname{run}\left(r, w, T_{r_{j}}\left(s\right)\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.run` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The total maps are applied from left to right. On a firable word this is the state reached by firing it.

**Definition 1.3 (Halted states).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}), \operatorname{Halted}\left(r, s\right) \Leftrightarrow \forall j \in J,\;\neg (d_{r_{j}}\leq s)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.Halted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

No rule is enabled.

**Definition 1.4 (Maximal finite firing sequences).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)})(w: \operatorname{List}\left(J\right)),\\&\quad \operatorname{IsMaximalWord}\left(r, s, w\right) \Leftrightarrow \operatorname{Firable}\left(r, w, s\right) \land \operatorname{Halted}\left(r, \operatorname{run}\left(r, w, s\right)\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.IsMaximalWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The word can be fired completely, and nothing can fire afterwards.

**Definition 1.5 (Infinite firing sequences).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)})(\sigma: \mathbb{N} \to J),\\&\quad \operatorname{IsInfiniteFiring}\left(r, s, \sigma\right) \Leftrightarrow \forall n \in \mathbb{N},\;\operatorname{Firable}\left(r, \sigma\left(0\right) \sigma\left(1\right) \cdot\cdot\cdot \sigma\left(n-1\right), s\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.IsInfiniteFiring` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All finite beginnings of the sequence are firable.

**Definition 1.6 (The capacity of a rule at a state).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{maxFirings}\left(r, s\right) \in \mathbb{N} \cup \{\infty\}\\&\quad \land (\neg (d_{r}\leq s) \Rightarrow \operatorname{maxFirings}\left(r, s\right)=0)\\&\quad \land (d_{r}\leq s \land (\forall i \in I,\;0\leq \delta_{r}\left(i\right)) \Rightarrow \operatorname{maxFirings}\left(r, s\right)=\infty)\\&\quad \land (d_{r}\leq s \land \neg (\forall i \in I,\;0\leq \delta_{r}\left(i\right)) \Rightarrow\\&\quad \quad \operatorname{maxFirings}\left(r, s\right)=1+\min_{i: \delta_{r}\left(i\right)<0} \lfloor \frac{s\left(i\right)-d_{r}\left(i\right)}{d_{r}\left(i\right)-a_{r}\left(i\right)} \rfloor)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.maxFirings` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the number of times the rule can fire from s when nothing else happens. It is zero when the rule is disabled, and infinite when it is enabled and removes nothing on balance. Otherwise the tightest register with a net loss decides.

**Definition 1.7 (The firing count of a rule).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\\&\quad (d_{r}\neq 0 \Rightarrow \operatorname{firingCount}\left(r, s\right)=\min_{i: d_{r}\left(i\right)\neq 0} \lfloor \frac{s\left(i\right)}{d_{r}\left(i\right)} \rfloor)\\&\quad \land (d_{r}=0 \Rightarrow \operatorname{firingCount}\left(r, s\right)=0)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/FiringSequences.firingCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The register of the guard with the smallest quotient decides. The value for a zero guard is a convention.

**Theorem 1.8 (The state equation).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))[\operatorname{DecidableEq}\left(J\right)](w: \operatorname{List}\left(J\right))(s: \mathbb{N}^{(I)}),\\&\quad \operatorname{Firable}\left(r, w, s\right) \Rightarrow \forall i \in I,\\&\quad \quad (\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=s\left(i\right)+\sum_{j \in J} \lvert w \rvert_{j} \cdot \delta_{r_{j}}\left(i\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.run_of_firable` (`✓ std3`). ∎

*Citation.* Tadao Murata (1989). *Petri nets: Properties, analysis and applications*. DOI: [10.1109/5.24143](https://doi.org/10.1109/5.24143).

*Commentary.*

The state after a firable word depends only on how often each letter occurs. Every firing of j contributes its displacement, and only finitely many letters occur, so the sum is finite even when J is infinite. No commutation is assumed. For Petri nets this identity is known as the state equation.

The word has to be firable. If the rule that removes one unit of A is applied to the zero state, nothing happens, while the right side gives -1 at A. This example was checked by hand and is not compiled in Lean.

**Theorem 1.9 (The firing count is the largest multiple of the guard below the state).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right)), d_{r}\neq 0 \Rightarrow \forall (s: \mathbb{N}^{(I)})\;(n: \mathbb{N}),\\&\quad n\leq \operatorname{firingCount}\left(r, s\right) \Leftrightarrow \forall i \in I,\;n \cdot d_{r}\left(i\right)\leq s\left(i\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.le_firingCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonzero guard, a number n is at most the smallest quotient exactly when n copies of the guard fit into the state. For a zero guard every n satisfies the right side, while the firing count is zero by convention.

**Theorem 1.10 (The capacity is the firing count exactly for reduced rules with nonzero guard).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right)),\\&\quad (\forall s \in \mathbb{N}^{(I)},\;\operatorname{maxFirings}\left(r, s\right)=\operatorname{firingCount}\left(r, s\right)) \Leftrightarrow \operatorname{Reduced}\left(r\right) \land d_{r}\neq 0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.maxFirings_eq_firingCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A reduced rule adds nothing to the registers of its guard. Each firing therefore uses up one copy of the guard, and the rule stops when no further copy fits.

Conversely, a rule with zero guard is enabled at the zero state, where its firing count is zero. For any other rule take the state d + max(d - a, 0). The rule fires at least twice from there. If its firing count is at least two as well, then d is at most max(d - a, 0) at every register, so a vanishes wherever d does not.

**Theorem 1.11 (A maximal firing sequence always exists).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\\&\quad (\exists w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right)) \lor (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.exists_maximalWord_or_infiniteFiring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep firing enabled rules. Either the process stops at a halted state, or it continues for ever. This holds for every family of rules.

**Theorem 1.12 (When the letter counts decide whether a word is firable).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})[\operatorname{DecidableEq}\left(J\right)](r: J \to \operatorname{Rule}\left(I\right)),\\&\quad (\forall (s: \mathbb{N}^{(I)})\;(w: \operatorname{List}\left(J\right)),\;\operatorname{Firable}\left(r, w, s\right) \Leftrightarrow \forall j \in J,\;\lvert w \rvert_{j}\leq \operatorname{maxFirings}\left(r_{j}, s\right))\\&\quad \Leftrightarrow (\forall j, t \in J,\;j\neq t \Rightarrow \forall i \in I,\;\delta_{r_{j}}\left(i\right)\neq 0 \Rightarrow d_{r_{t}}\left(i\right)\leq \min\left(a_{r_{j}}\left(i\right), d_{r_{j}}\left(i\right)\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.firable_iff_count_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tadao Murata (1989). *Petri nets: Properties, analysis and applications*. DOI: [10.1109/5.24143](https://doi.org/10.1109/5.24143).

*Acknowledgement.* Benjamin Bond; Lionel Levine (2016). *Abelian Networks I. Foundations and Examples*. DOI: [10.1137/15m1030984](https://doi.org/10.1137/15m1030984). URL: <https://arxiv.org/abs/1309.3445>.

*Commentary.*

The left side says that one number for each rule describes all firable words. The right side says that the guard of each rule is at most a_j and at most d_j wherever another rule j changes the state, so firing one rule never affects whether another is enabled. Each rule can then be followed on its own, and it can fire as long as its capacity is not used up. In particular every rearrangement of a firable word is firable.

For the converse, compare the words j t and t at a state where j is enabled. By the left side they are firable at the same states, so firing j never changes whether t is enabled. Testing this at the smallest states that meet both guards before or after the firing bounds the guard of t.

When all displacements are nonzero and pairwise different, the right side holds exactly when the maps commute pairwise, by the commutation criterion for two guarded rules. Commutation alone is not enough. Two copies of the rule that removes one unit of C commute, and each has capacity one at the state with a single unit of C, but the word that contains both letters is not firable there. The rule that requires one unit of C and returns it commutes with the rule that removes one unit of C and has infinite capacity at the same state, but it cannot fire after the other rule. These examples were checked by hand and are not compiled in Lean.

That the number of firings of each rule is the same under all complete schedules is known for abelian networks, and a Petri net in which no enabled transition is ever disabled by another is called persistent. The explicit capacities and the converse are derived here.

**Theorem 1.13 (All maximal firing sequences of rules that do not interfere).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))[\operatorname{DecidableEq}\left(J\right)],\\&\quad (\forall j, t \in J,\;j\neq t \Rightarrow \forall i \in I,\;\delta_{r_{j}}\left(i\right)\neq 0 \Rightarrow d_{r_{t}}\left(i\right)\leq \min\left(a_{r_{j}}\left(i\right), d_{r_{j}}\left(i\right)\right)) \Rightarrow\\&\quad \forall (s: \mathbb{N}^{(I)}),\\&\quad (\sum_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right)<\infty \Rightarrow\\&\quad \quad \neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right))\\&\quad \quad \land (\forall w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Leftrightarrow \forall j \in J,\;\lvert w \rvert_{j}=\operatorname{maxFirings}\left(r_{j}, s\right))\\&\quad \quad \land \left|\{w \in \operatorname{List}\left(J\right) \mid \operatorname{IsMaximalWord}\left(r, s, w\right)\}\right| \cdot \prod_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right)! = (\sum_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right))!\\&\quad \quad \land (\forall w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Rightarrow \left|w\right|=\sum_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right) \land\\&\quad \quad \quad (\forall i \in I,\;(\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=s\left(i\right)+\sum_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right) \cdot \delta_{r_{j}}\left(i\right))))\\&\quad \land (\sum_{j \in J} \operatorname{maxFirings}\left(r_{j}, s\right)=\infty \Rightarrow\\&\quad \quad (\forall w \in \operatorname{List}\left(J\right),\;\neg \operatorname{IsMaximalWord}\left(r, s, w\right)) \land (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FiringSequences.maximal_firing_sequences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tadao Murata (1989). *Petri nets: Properties, analysis and applications*. DOI: [10.1109/5.24143](https://doi.org/10.1109/5.24143).

*Acknowledgement.* Benjamin Bond; Lionel Levine (2016). *Abelian Networks I. Foundations and Examples*. DOI: [10.1137/15m1030984](https://doi.org/10.1137/15m1030984). URL: <https://arxiv.org/abs/1309.3445>.

*Commentary.*

The hypothesis is the condition from the previous theorem, which holds for all pairwise commuting rules with nonzero and pairwise different displacements. Suppose that the capacities have a finite sum K. Then every schedule stops, whatever it does. The maximal firing sequences are exactly the words in which each rule occurs as often as its capacity, so there are K! divided by the product of the factorials of the capacities; the formula states this without a division. All of them have length K and end in the same state.

If the sum is infinite, no schedule ever stops: a finite firable word uses up only a finite part of the supply, so another firing remains possible.

The family may be infinite. When K is finite, only finitely many capacities are nonzero, and the sums and the product have finitely many terms different from zero and one respectively.

The hypothesis cannot be replaced by commutation. Two copies of the rule that removes one unit of C commute, and at the state with a single unit of C their capacities have the sum two, but every maximal firing sequence has length one. This example was checked by hand and is not compiled in Lean.

Abelian networks show the same pattern: either every schedule can run for ever, or all complete schedules process each letter equally often. The explicit letter counts, the number of sequences and the final state for guarded rules are derived here.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.Firable`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.Halted`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.IsInfiniteFiring`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.IsMaximalWord`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.exists_maximalWord_or_infiniteFiring`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.firable_iff_count_le`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.firingCount`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.le_firingCount`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.maxFirings`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.maxFirings_eq_firingCount`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.maximal_firing_sequences`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.run`
- Truth anchor: `D5/S0/Computability/GuardedRules/FiringSequences.run_of_firable`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
