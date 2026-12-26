# Schedules of Commuting Reduced Rules

## Abstract

Commuting reduced guarded rules halt in one predictable state, and the longest single firing count is the number of parallel rounds they need.

A guarded rule (a, d) may fire at a state s when d is at most s at every register; firing replaces s by s - d + a. The rule is reduced when no register occurs in both a and d. This section concerns families of reduced rules, no two of them equal, whose maps commute pairwise. Write k_j for the firing count of rule j at the initial state s, the smallest quotient of s(i) by d_j(i), rounded down, over the registers i of the guard.

Such a family behaves like independent machines that share no input. All schedules halt in one state, which a closed formula gives in advance, and the only freedom left is time: how many steps or parallel rounds a schedule takes.

A state is a vector of natural numbers with one entry for each register in I and finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is an integer vector, and T_r is the map on states that fires r when it may fire and changes nothing otherwise.

A word is a finite list of rule names, |w|_j counts the letter j in the word w, and run(r, w, s) is the state after applying the maps of its letters to s in order. The word is a maximal firing sequence from s when each letter is enabled at its turn and no rule is enabled at the end, and an infinite sequence of names is an infinite firing when all its finite beginnings can be fired.

**Definition 1.1 (The predicted final state).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)})(i: I),\\&\quad \operatorname{finalState}\left(r, s\right)\left(i\right)=(s\left(i\right): \mathbb{Z})+\sum_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right) \cdot \delta_{r_{j}}\left(i\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.finalState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each rule contributes its displacement as often as its firing count says. The entries are integers. The sum is read as zero when infinitely many of its terms are nonzero.

**Definition 1.2 (Joint firing of a finite set of rules).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(W: \operatorname{Finset}\left(J\right))(s: \mathbb{N}^{(I)}),\\&\quad \operatorname{fireSet}\left(r, W, s\right)=s-\sum_{j \in W} d_{r_{j}}+\sum_{j \in W} a_{r_{j}}\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.fireSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All members of W fire once at the same moment. The subtraction is truncated at zero in every register.

**Definition 1.3 (Strategies by rounds).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{RoundsFirable}\left(r, [], s\right)\\&\quad \land (\forall (W: \operatorname{Finset}\left(J\right))\;(V: \operatorname{List}\left(\operatorname{Finset}\left(J\right)\right)),\;\operatorname{RoundsFirable}\left(r, W V, s\right) \Leftrightarrow\\&\quad \quad \sum_{j \in W} d_{r_{j}}\leq s \land \operatorname{RoundsFirable}\left(r, V, \operatorname{fireSet}\left(r, W, s\right)\right))\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.RoundsFirable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A strategy is a list of finite sets, one set for each round, and W V is the list with first entry W followed by the list V. The state must cover all guards of a round at once.

**Definition 1.4 (The state after a list of rounds).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{runRounds}\left(r, [], s\right)=s\\&\quad \land (\forall (W: \operatorname{Finset}\left(J\right))\;(V: \operatorname{List}\left(\operatorname{Finset}\left(J\right)\right)),\\&\quad \quad \operatorname{runRounds}\left(r, W V, s\right)=\operatorname{runRounds}\left(r, V, \operatorname{fireSet}\left(r, W, s\right)\right))\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.runRounds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rounds are applied from left to right.

**Definition 1.5 (The set of enabled rules).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\\&\quad (\{j \in J \mid d_{r_{j}}\leq s\}\text{ is finite} \Rightarrow \operatorname{enabledSet}\left(r, s\right)=\{j \in J \mid d_{r_{j}}\leq s\})\\&\quad \land (\{j \in J \mid d_{r_{j}}\leq s\}\text{ is infinite} \Rightarrow \operatorname{enabledSet}\left(r, s\right)=\emptyset)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.enabledSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value for infinitely many enabled rules is a convention that never matters for the families considered here.

**Definition 1.6 (The greedy strategy).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\;\operatorname{greedy}\left(r, 0, s\right)=[]\\&\quad \land (\forall n \in \mathbb{N},\;\operatorname{greedy}\left(r, n+1, s\right)=\operatorname{enabledSet}\left(r, s\right) \operatorname{greedy}\left(r, n, \operatorname{fireSet}\left(r, \operatorname{enabledSet}\left(r, s\right), s\right)\right))\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ReducedSchedules.greedy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In each of n rounds every enabled rule fires once. The first entry of the list is the set of rules enabled at s, and the rest is the strategy from the state after that round.

**Theorem 1.7 (Every schedule halts in the predicted state).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))[\operatorname{DecidableEq}\left(J\right)],\\&\quad (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land \operatorname{Injective}\left(r\right) \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}}) \Rightarrow\\&\quad ((\exists s \in \mathbb{N}^{(I)},\;\exists w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right)) \Leftrightarrow (\forall j \in J,\;d_{r_{j}}\neq 0))\\&\quad \land ((\forall j \in J,\;d_{r_{j}}\neq 0) \Rightarrow \forall (s: \mathbb{N}^{(I)}),\\&\quad \quad \{j \mid \operatorname{firingCount}\left(r_{j}, s\right)\neq 0\}\text{ is finite} \land \sum_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right)\leq \sum_{i \in I} s\left(i\right)\\&\quad \quad \land \neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, s, \sigma\right)) \land (\exists w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right))\\&\quad \quad \land (\forall w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Leftrightarrow \forall j \in J,\;\lvert w \rvert_{j}=\operatorname{firingCount}\left(r_{j}, s\right))\\&\quad \quad \land (\forall w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, s, w\right) \Rightarrow\\&\quad \quad \quad \left|w\right|=\sum_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right) \land (\forall i \in I,\;(\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=\operatorname{finalState}\left(r, s\right)\left(i\right))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ReducedSchedules.halts_of_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rule with zero guard is enabled everywhere, so a family with such a rule never halts. When all guards are nonzero, every schedule from every state halts. The rules that fire, and the number of their firings, are the same under every schedule, and so are the length and the final state.

For the bound on the length, note that the guards are pairwise disjoint and that no numerator refills them. Each firing removes at least one unit from the registers of its own guard, and these units are never replaced.

Each assumption on the family is needed. The single rule that requires one unit of A and one of C and returns only C is not reduced. From two units of A and one of C it fires twice, but its firing count is one. The rule that removes one unit of A, listed twice, fires once in total from one unit of A, but both copies have firing count one. The rules A to B and B to nothing do not commute, and from one unit of A the second fires once although its firing count is zero. These examples were checked by hand and are not compiled in Lean.

**Theorem 1.8 (The final state after applying the maps along any word).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right))[\operatorname{DecidableEq}\left(J\right)],\\&\quad (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land \operatorname{Injective}\left(r\right) \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\\&\quad \land (\forall j \in J,\;d_{r_{j}}\neq 0) \Rightarrow \forall (s: \mathbb{N}^{(I)})\;(w: \operatorname{List}\left(J\right)),\\&\quad (\forall i \in I,\;(\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=s\left(i\right)+\sum_{j \in J} \min\left(\lvert w \rvert_{j}, \operatorname{firingCount}\left(r_{j}, s\right)\right) \cdot \delta_{r_{j}}\left(i\right))\\&\quad \land ((\forall i \in I,\;(\operatorname{run}\left(r, w, s\right)\left(i\right): \mathbb{Z})=\operatorname{finalState}\left(r, s\right)\left(i\right)) \Leftrightarrow \forall j \in J,\;\operatorname{firingCount}\left(r_{j}, s\right)\leq \lvert w \rvert_{j})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ReducedSchedules.run_of_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the maps of the letters are applied one after another even when a rule is disabled, in which case nothing happens. A letter j is effective the first k_j times it occurs, and idle after that. The word therefore reaches the final state exactly when it contains every letter j at least k_j times, in any order and with any surplus.

The three examples given for the previous theorem also violate this formula, for the words in which every rule fires as often as it can. A rule with zero guard has firing count zero by convention but fires at every occurrence, so the guards have to be nonzero. This was checked by hand and is not compiled in Lean.

**Theorem 1.9 (The number of parallel rounds).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right)),\\&\quad (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land \operatorname{Injective}\left(r\right) \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\\&\quad \land (\forall j \in J,\;d_{r_{j}}\neq 0) \Rightarrow \forall (s: \mathbb{N}^{(I)}),\\&\quad (\forall j \in J,\;j \in \operatorname{enabledSet}\left(r, s\right) \Leftrightarrow d_{r_{j}}\leq s) \land \sum_{j \in \operatorname{enabledSet}\left(r, s\right)} d_{r_{j}}\leq s\\&\quad \land (\forall n \in \mathbb{N},\;\operatorname{RoundsFirable}\left(r, \operatorname{greedy}\left(r, n, s\right), s\right) \land\\&\quad \quad (\operatorname{Halted}\left(r, \operatorname{runRounds}\left(r, \operatorname{greedy}\left(r, n, s\right), s\right)\right) \Leftrightarrow \max_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right)\leq n))\\&\quad \land (\forall V \in \operatorname{List}\left(\operatorname{Finset}\left(J\right)\right),\;\operatorname{RoundsFirable}\left(r, V, s\right) \land \operatorname{Halted}\left(r, \operatorname{runRounds}\left(r, V, s\right)\right) \Rightarrow\\&\quad \quad \max_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right)\leq \left|V\right| \land (\forall i \in I,\;(\operatorname{runRounds}\left(r, V, s\right)\left(i\right): \mathbb{Z})=\operatorname{finalState}\left(r, s\right)\left(i\right)))\\&\quad \land (\forall v \in \operatorname{List}\left(\operatorname{List}\left(J\right)\right),\;(\forall w \in v,\;\operatorname{Nodup}\left(w\right)) \land \operatorname{IsMaximalWord}\left(r, s, \operatorname{flatten}\left(v\right)\right) \Rightarrow\\&\quad \quad \max_{j \in J} \operatorname{firingCount}\left(r_{j}, s\right)\leq \left|v\right|)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ReducedSchedules.rounds_of_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All enabled rules can fire together, because their guards use different registers. Firing all of them in every round lowers each positive k_j by one, so the greedy strategy halts after exactly max k_j rounds. No strategy is faster, since a round fires each rule at most once, and every strategy that halts ends in the predicted state.

The last part treats rounds whose rules fire one after another. There v is a list of words without repeated letters, one word for each round, and flatten(v) is their concatenation. Letting the rules of a round act in sequence does not save a round.

The maximum is that of a bounded family of natural numbers, and it is zero when nothing can fire.

The assumptions are needed here as well. From two units of A and one of C, the rule that requires A and C and returns only C takes two rounds instead of one. Two copies of the rule that removes one unit of A are both enabled at one unit of A, but they cannot fire together. The rules A to B and B to nothing take two rounds from one unit of A, and the larger firing count is one. A rule with zero guard has firing count zero and never halts. These examples were checked by hand and are not compiled in Lean.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.RoundsFirable`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.enabledSet`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.finalState`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.fireSet`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.greedy`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.halts_of_commuting`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.rounds_of_commuting`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.runRounds`
- Truth anchor: `D5/S0/Computability/GuardedRules/ReducedSchedules.run_of_commuting`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
- Dependency: [D5/S0/Computability/GuardedRules/FiringSequences](FiringSequences.md)
