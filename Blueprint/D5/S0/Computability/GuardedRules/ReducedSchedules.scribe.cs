using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class ReducedSchedulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/ReducedSchedules.";

    private static readonly Formula
        I = F.Id("I"), J = F.Id("J"), V = F.Id("V"), W = F.Id("W"),
        i = F.Id("i"), j = F.Id("j"), n = F.Id("n"), r = F.Id("r"),
        s = F.Id("s"), v = F.Id("v"), w = F.Id("w");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Commuting reduced guarded rules halt in one predictable state, and the longest single firing count is the number of parallel rounds they need.",
        H("Schedules of Commuting Reduced Rules"),
        Blocks(
            Paragraph(Text("A guarded rule (a, d) may fire at a state s when d is at most s at every register; "
                + "firing replaces s by s - d + a. The rule is reduced when no register occurs in both a "
                + "and d. This section concerns families of reduced rules, no two of them equal, whose maps "
                + "commute pairwise. Write k_j for the firing count of rule j at the initial state s, the "
                + "smallest quotient of s(i) by d_j(i), rounded down, over the registers i of the guard.")),
            Paragraph(Text("Such a family behaves like independent machines that share no input. All schedules halt "
                + "in one state, which a closed formula gives in advance, and the only freedom left is "
                + "time: how many steps or parallel rounds a schedule takes.")),
            Paragraph(Text("A state is a vector of natural numbers with one entry for each register in I and "
                + "finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors "
                + "d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is "
                + "an integer vector, and T_r is the map on states that fires r when it may fire and "
                + "changes nothing otherwise.")),
            Paragraph(Text("A word is a finite list of rule names, |w|_j counts the letter j in the word w, and "
                + "run(r, w, s) is the state after applying the maps of its letters to s in order. The word "
                + "is a maximal firing sequence from s when each letter is enabled at its turn and no rule "
                + "is enabled at the end, and an infinite sequence of names is an infinite firing when all "
                + "its finite beginnings can be fired.")),
            Definition("final-state-formula", "finalState", "The predicted final state",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s), Typed(I, i))),
                    Indent(FinalStateAt(i), Eq, InZ(At(s, i)), Plus,
                        Over(Sum, Seq(j, Sp, InMacro, Sp, J), Seq(Firings(j), Sp, Cdot, Sp, At(Shift(Sub(r, j)), i))))),
                Paragraph(Text("Each rule contributes its displacement as often as its firing count says. The entries "
                + "are integers. The sum is read as zero when infinitely many of its terms are nonzero."))),
            Definition("joint-firing", "fireSet", "Joint firing of a finite set of rules",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(FiniteSets, W), Typed(States(I), s))),
                    Indent(Fn("fireSet", r, W, s), Eq, s, Minus, Over(Sum, Seq(j, Sp, InMacro, Sp, W), Den(Sub(r, j))),
                        Plus, Over(Sum, Seq(j, Sp, InMacro, Sp, W), Num(Sub(r, j))))),
                Paragraph(Text("All members of W fire once at the same moment. The subtraction is truncated at zero in "
                + "every register."))),
            Definition("firable-rounds", "RoundsFirable", "Strategies by rounds",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), SemiSpace, Fn("RoundsFirable", r, Empty, s)),
                    Indent(Land, Sp, Open, Forall, Sp, Typed(FiniteSets, W), SemiSpace, Typed(Rounds, V), Comma,
                        SemiSpace, Fn("RoundsFirable", r, Seq(W, Sp, V), s), Sp, Leftrightarrow),
                    Indent(Indent(Over(Sum, Seq(j, Sp, InMacro, Sp, W), Den(Sub(r, j))), Leq, Sp, s, Sp, Land, Sp,
                        Fn("RoundsFirable", r, V, Fn("fireSet", r, W, s)), Close))),
                Paragraph(Text("A strategy is a list of finite sets, one set for each round, and W V is the list with "
                + "first entry W followed by the list V. The state must cover all guards of a round at "
                + "once."))),
            Definition("state-after-rounds", "runRounds", "The state after a list of rounds",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), SemiSpace, Fn("runRounds", r, Empty, s), Eq, s),
                    Indent(Land, Sp, Open, Forall, Sp, Typed(FiniteSets, W), SemiSpace, Typed(Rounds, V), Comma),
                    Indent(Indent(Fn("runRounds", r, Seq(W, Sp, V), s), Eq, Fn("runRounds", r, V, Fn("fireSet", r, W, s)), Close))),
                Paragraph(Text("The rounds are applied from left to right."))),
            Definition("enabled-set", "enabledSet", "The set of enabled rules",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s))),
                    Indent(Open, Finite(Enabled), Sp, Rightarrow, Sp, Fn("enabledSet", r, s), Eq, Enabled, Close),
                    Indent(Land, Sp, Open, Enabled, Say("is", "infinite"), Sp, Rightarrow, Sp, Fn("enabledSet", r, s), Eq, Emptyset, Close)),
                Paragraph(Text("The value for infinitely many enabled rules is a convention that never matters for the "
                + "families considered here."))),
            Definition("greedy-strategy", "greedy", "The greedy strategy",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), SemiSpace, Fn("greedy", r, D(0), s), Eq, Empty),
                    Indent(Land, Sp, Paren(All(n, N, Seq(Fn("greedy", r, Seq(n, Plus, D(1)), s), Eq,
                        Fn("enabledSet", r, s), Sp, Fn("greedy", r, n, Fn("fireSet", r, Fn("enabledSet", r, s), s))))))),
                Paragraph(Text("In each of n rounds every enabled rule fires once. The first entry of the list is the "
                + "set of rules enabled at s, and the rest is the strategy from the state after that round."))),
            Theorem("commuting-reduced-rules-halt", "halts_of_commuting", "Every schedule halts in the predicted state",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Instance("DecidableEq", J))),
                    Indent(CommutingFamily, Sp, Rightarrow),
                    Indent(Open, Paren(Some(s, States(I), Some(w, Words, Maximal))), Sp, Leftrightarrow, Sp, Guards, Close),
                    Indent(Land, Sp, Open, Guards, Sp, Rightarrow, Sp, Forall, Sp, Typed(States(I), s), Comma),
                    Indent(Indent(Finite(SetOf(j, Seq(Firings(j), Neq, Sp, D(0)))), Sp, Land, Sp,
                        Total, Leq, Sp, Over(Sum, Seq(i, Sp, InMacro, Sp, I), At(s, i)))),
                    Indent(Indent(Land, Sp, Not(Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)),
                        Fn("IsInfiniteFiring", r, s, SigmaLower)))), Sp, Land, Sp, Paren(Some(w, Words, Maximal)))),
                    Indent(Indent(Land, Sp, Paren(All(w, Words, Seq(Maximal, Sp, Leftrightarrow, Sp,
                        All(j, J, Seq(Count(j, w), Eq, Firings(j)))))))),
                    Indent(Indent(Land, Sp, Open, Forall, Sp, w, Sp, InMacro, Sp, Words, Comma, SemiSpace, Maximal, Sp, Rightarrow)),
                    Indent(Indent(Indent(new Formula.Absolute(w), Eq, Total, Sp, Land, Sp,
                        Paren(All(i, I, Seq(InZ(At(Fn("run", r, w, s), i)), Eq, FinalStateAt(i)))), Close, Close)))), AssessedProvenance.FromRepo(),
                "A rule with zero guard is enabled everywhere, so a family with such a rule never halts. "
                + "When all guards are nonzero, every schedule from every state halts. The rules that fire, "
                + "and the number of their firings, are the same under every schedule, and so are the "
                + "length and the final state.",
                "For the bound on the length, note that the guards are pairwise disjoint and that no "
                + "numerator refills them. Each firing removes at least one unit from the registers of its "
                + "own guard, and these units are never replaced.",
                "Each assumption on the family is needed. The single rule that requires one unit of A and "
                + "one of C and returns only C is not reduced. From two units of A and one of C it fires "
                + "twice, but its firing count is one. The rule that removes one unit of A, listed twice, "
                + "fires once in total from one unit of A, but both copies have firing count one. The rules "
                + "A to B and B to nothing do not commute, and from one unit of A the second fires once "
                + "although its firing count is zero. These examples were checked by hand and are not "
                + "compiled in Lean."),
            Theorem("final-state-from-any-long-word", "run_of_commuting", "The final state after applying the maps along any word",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Instance("DecidableEq", J))),
                    Indent(CommutingFamily),
                    Indent(Land, Sp, Guards, Sp, Rightarrow, Sp, Forall, Sp, Typed(States(I), s), SemiSpace, Typed(Words, w), Comma),
                    Indent(Open, Forall, Sp, i, Sp, InMacro, Sp, I, Comma, SemiSpace, InZ(At(Fn("run", r, w, s), i)), Eq,
                        At(s, i), Plus, Over(Sum, Seq(j, Sp, InMacro, Sp, J),
                            Seq(Minimum(Count(j, w), Firings(j)), Sp, Cdot, Sp, At(Shift(Sub(r, j)), i))), Close),
                    Indent(Land, Sp, Open, Paren(All(i, I, Seq(InZ(At(Fn("run", r, w, s), i)), Eq, FinalStateAt(i)))),
                        Sp, Leftrightarrow, Sp, All(j, J, Seq(Firings(j), Leq, Sp, Count(j, w))), Close)), AssessedProvenance.FromRepo(),
                "Here the maps of the letters are applied one after another even when a rule is disabled, "
                + "in which case nothing happens. A letter j is effective the first k_j times it occurs, "
                + "and idle after that. The word therefore reaches the final state exactly when it contains "
                + "every letter j at least k_j times, in any order and with any surplus.",
                "The three examples given for the previous theorem also violate this formula, for the words "
                + "in which every rule fires as often as it can. A rule with zero guard has firing count "
                + "zero by convention but fires at every occurrence, so the guards have to be nonzero. This "
                + "was checked by hand and is not compiled in Lean."),
            Theorem("rounds-of-commuting-rules", "rounds_of_commuting", "The number of parallel rounds",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r))),
                    Indent(CommutingFamily),
                    Indent(Land, Sp, Guards, Sp, Rightarrow, Sp, Forall, Sp, Typed(States(I), s), Comma),
                    Indent(Paren(All(j, J, Seq(j, Sp, InMacro, Sp, Fn("enabledSet", r, s), Sp, Leftrightarrow, Sp, Den(Sub(r, j)), Leq, Sp, s))),
                        Sp, Land, Sp, Over(Sum, Seq(j, Sp, InMacro, Sp, Fn("enabledSet", r, s)), Den(Sub(r, j))), Leq, Sp, s),
                    Indent(Land, Sp, Open, Forall, Sp, n, Sp, InMacro, Sp, N, Comma, SemiSpace,
                        Fn("RoundsFirable", r, Fn("greedy", r, n, s), s), Sp, Land),
                    Indent(Indent(Paren(Seq(Fn("Halted", r, Fn("runRounds", r, Fn("greedy", r, n, s), s)), Sp, Leftrightarrow, Sp,
                        Longest, Leq, Sp, n)), Close)),
                    Indent(Land, Sp, Open, Forall, Sp, V, Sp, InMacro, Sp, Rounds, Comma, SemiSpace,
                        Fn("RoundsFirable", r, V, s), Sp, Land, Sp, Fn("Halted", r, Fn("runRounds", r, V, s)), Sp, Rightarrow),
                    Indent(Indent(Longest, Leq, Sp, new Formula.Absolute(V), Sp, Land, Sp,
                        Paren(All(i, I, Seq(InZ(At(Fn("runRounds", r, V, s), i)), Eq, FinalStateAt(i)))), Close)),
                    Indent(Land, Sp, Open, Forall, Sp, v, Sp, InMacro, Sp, Fn("List", Words), Comma, SemiSpace,
                        Paren(Seq(Forall, Sp, w, Sp, InMacro, Sp, v, Comma, SemiSpace, Fn("Nodup", w))), Sp, Land, Sp,
                        Fn("IsMaximalWord", r, s, Fn("flatten", v)), Sp, Rightarrow),
                    Indent(Indent(Longest, Leq, Sp, new Formula.Absolute(v), Close))), AssessedProvenance.FromRepo(),
                "All enabled rules can fire together, because their guards use different registers. "
                + "Firing all of them in every round lowers each positive k_j by one, so the greedy "
                + "strategy halts after exactly max k_j rounds. No strategy is faster, since a round fires "
                + "each rule at most once, and every strategy that halts ends in the predicted state.",
                "The last part treats rounds whose rules fire one after another. There v is a list of "
                + "words without repeated letters, one word for each round, and flatten(v) is their "
                + "concatenation. Letting the rules of a round act in sequence does not save a round.",
                "The maximum is that of a bounded family of natural numbers, and it is zero when nothing "
                + "can fire.",
                "The assumptions are needed here as well. From two units of A and one of C, the rule that "
                + "requires A and C and returns only C takes two rounds instead of one. Two copies of the "
                + "rule that removes one unit of A are both enabled at one unit of A, but they cannot fire "
                + "together. The rules A to B and B to nothing take two rounds from one unit of A, and the "
                + "larger firing count is one. A rule with zero guard has firing count zero and never "
                + "halts. These examples were checked by hand and are not compiled in Lean.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/FiringSequences")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula FinalStateAt(Formula register) => At(Fn("finalState", r, s), register);

    private static Formula Firings(Formula letter) => Fn("firingCount", Sub(r, letter), s);

    private static Formula FiniteSets => Fn("Finset", J);

    private static Formula Rounds => Fn("List", FiniteSets);

    private static Formula Words => Fn("List", J);

    private static Formula Empty => Seq(OpenBracket, CloseBracket);

    private static Formula Enabled => SetOf(Seq(j, Sp, InMacro, Sp, J), Seq(Den(Sub(r, j)), Leq, Sp, s));

    private static Formula Maximal => Fn("IsMaximalWord", r, s, w);

    private static Formula Total => Over(Sum, Seq(j, Sp, InMacro, Sp, J), Firings(j));

    private static Formula Longest => Over(Max, Seq(j, Sp, InMacro, Sp, J), Firings(j));

    private static Formula Guards => Paren(All(j, J, Seq(Den(Sub(r, j)), Neq, Sp, D(0))));

    private static Formula CommutingFamily => Join(Land, Paren(All(j, J, Fn("Reduced", Sub(r, j)))),
        Fn("Injective", r), Paren(AllCommute(J)));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Type => Op("Type");

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula States(Formula registers) => Seq(N, Caret, Grp(Open, registers, Close));

    private static Formula Rule(Formula registers) => Fn("Rule", registers);

    private static Formula Num(Formula rule) => Sub(F.Id("a"), rule);

    private static Formula Den(Formula rule) => Sub(F.Id("d"), rule);

    private static Formula Shift(Formula rule) => Sub(DeltaLower, rule);

    private static Formula Map(Formula rule) => Sub(F.Id("T"), rule);

    private static Formula Count(Formula letter, Formula word) =>
        Sub(Seq(Lvert, Sp, word, Sp, Rvert), letter);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula Join(Formula connective, params Formula[] parts) =>
        parts.Aggregate((left, right) => Seq(left, Sp, connective, Sp, right));

    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Some(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Given(params Formula[] binders) => Seq(Forall, Sp, Seq(binders), Comma);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Fn(name, type), CloseBracket);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));

    private static Formula SetOf(Formula variable, Formula condition) =>
        Seq(OpenBrace, variable, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) })]));

    private static Formula Finite(Formula set) => Seq(set, Say("is", "finite"));

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula Over(Formula op, Formula range, Formula body) =>
        Seq(op, Underscore, Grp(range), Sp, body);

    private static Formula InZ(Formula value) => Seq(Open, value, Colon, Sp, Z, Close);

    private static Formula Minimum(params Formula[] values) => new Formula.Apply(Min, [.. values]);

    private static Formula Commutes(Formula left, Formula right) =>
        Seq(Map(left), Sp, Circ, Sp, Map(right), Eq, Map(right), Sp, Circ, Sp, Map(left));

    private static Formula AllCommute(Formula names) => Seq(
        Forall, Sp, F.Id("j"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, names, Comma, SemiSpace,
        F.Id("j"), Neq, Sp, F.Id("t"), Sp, Rightarrow, Sp,
        Commutes(Sub(F.Id("r"), F.Id("j")), Sub(F.Id("r"), F.Id("t"))));
}
