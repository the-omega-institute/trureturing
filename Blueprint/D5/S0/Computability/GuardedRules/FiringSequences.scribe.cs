using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class FiringSequencesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/FiringSequences.";
    private static readonly LibraryNoteRef PetriNets =
        LibraryNoteRef.Create("D5/L/Computability/murata1989petrinets");
    private static readonly LibraryNoteRef AbelianNetworks =
        LibraryNoteRef.Create("D5/L/Computability/bondlevine2016abelian");

    private static readonly Formula
        I = F.Id("I"), J = F.Id("J"), i = F.Id("i"), j = F.Id("j"),
        n = F.Id("n"), r = F.Id("r"), s = F.Id("s"), t = F.Id("t"),
        w = F.Id("w");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The capacities of the single rules determine which words can fire exactly when no rule can affect the guard of another, and then they determine all maximal firing sequences.",
        H("Firing Sequences of Commuting Rules"),
        Blocks(
            Paragraph(Text("A guarded rule (a, d) may fire at a state s when d is at most s at every register; "
                + "firing replaces s by s - d + a. Given a family of rules, a schedule chooses which "
                + "enabled rule fires next. A word lists the names of the rules in the order in which they "
                + "fire, and |w|_j denotes the number of times the letter j occurs in the word w.")),
            Paragraph(Text("A state is a vector of natural numbers with one entry for each register in I and "
                + "finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors "
                + "d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is "
                + "an integer vector, and T_r is the map on states that fires r when it may fire and "
                + "changes nothing otherwise.")),
            Paragraph(Text("Suppose that at every register changed by a rule j the guard of every other rule is at "
                + "most both a_j and d_j. Then no rule can enable or disable another. Each rule has its own "
                + "supply of firings, fixed by the initial state, and a schedule only decides how these "
                + "firings are interleaved. By the commutation criterion for two guarded rules, a family "
                + "with nonzero and pairwise different displacements has this property exactly when the maps "
                + "of its rules commute pairwise.")),
            Definition("firable-words", "Firable", "Firable words",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), SemiSpace, Fn("Firable", r, Empty, s)),
                    Indent(Land, Sp, All(j, J, Seq(Forall, Sp, w, Sp, InMacro, Sp, Words, Comma, SemiSpace,
                        Fn("Firable", r, Seq(j, Sp, w), s), Sp, Leftrightarrow, Sp,
                        Den(Sub(r, j)), Leq, Sp, s, Sp, Land, Sp,
                        Fn("Firable", r, w, At(Map(Sub(r, j)), s)))))),
                Paragraph(Text("Here [] is the empty word, and j w is the word that starts with the letter j and "
                + "continues with w. Each letter must be enabled at the moment when it is reached."))),
            Definition("state-after-a-word", "run", "The state after a word",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), SemiSpace, Fn("run", r, Empty, s), Eq, s),
                    Indent(Land, Sp, All(j, J, Seq(Forall, Sp, w, Sp, InMacro, Sp, Words, Comma, SemiSpace,
                        Fn("run", r, Seq(j, Sp, w), s), Eq, Fn("run", r, w, At(Map(Sub(r, j)), s)))))),
                Paragraph(Text("The total maps are applied from left to right. On a firable word this is the state "
                + "reached by firing it."))),
            Definition("halted-states", "Halted", "Halted states",
                Rows(Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s)), Sp,
                    Fn("Halted", r, s), Sp, Leftrightarrow, Sp, All(j, J, Not(Paren(Seq(Den(Sub(r, j)), Leq, Sp, s)))))),
                Paragraph(Text("No rule is enabled."))),
            Definition("maximal-words", "IsMaximalWord", "Maximal finite firing sequences",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s), Typed(Words, w))),
                    Indent(Fn("IsMaximalWord", r, s, w), Sp, Leftrightarrow, Sp, Fn("Firable", r, w, s), Sp, Land, Sp,
                        Fn("Halted", r, Fn("run", r, w, s)))),
                Paragraph(Text("The word can be fired completely, and nothing can fire afterwards."))),
            Definition("infinite-firing-sequences", "IsInfiniteFiring", "Infinite firing sequences",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s), Typed(Seq(N, Sp, To, Sp, J), SigmaLower))),
                    Indent(Fn("IsInfiniteFiring", r, s, SigmaLower), Sp, Leftrightarrow, Sp, All(n, N,
                        Fn("Firable", r, Seq(At(SigmaLower, D(0)), Sp, At(SigmaLower, D(1)), Sp, Cdot, Cdot, Cdot, Sp,
                            At(SigmaLower, Seq(n, Minus, D(1)))), s)))),
                Paragraph(Text("All finite beginnings of the sequence are firable."))),
            Definition("capacity-of-a-rule", "maxFirings", "The capacity of a rule at a state",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r), Typed(States(I), s)), SemiSpace,
                        Capacity(r), Sp, InMacro, Sp, NInf),
                    Indent(Land, Sp, Paren(Seq(Not(Paren(Seq(Den(r), Leq, Sp, s))), Sp, Rightarrow, Sp,
                        Capacity(r), Eq, D(0)))),
                    Indent(Land, Sp, Paren(Seq(Den(r), Leq, Sp, s, Sp, Land, Sp,
                        Paren(All(i, I, Seq(D(0), Leq, Sp, At(Shift(r), i)))), Sp, Rightarrow, Sp,
                        Capacity(r), Eq, Infty))),
                    Indent(Land, Sp, Open, Den(r), Leq, Sp, s, Sp, Land, Sp,
                        Not(Paren(All(i, I, Seq(D(0), Leq, Sp, At(Shift(r), i))))), Sp, Rightarrow),
                    Indent(Indent(Capacity(r), Eq, D(1), Plus, Over(Min, Seq(i, Colon, Sp, At(Shift(r), i), Lt, D(0)),
                        Floor(Seq(At(s, i), Minus, At(Den(r), i)), Seq(At(Den(r), i), Minus, At(Num(r), i)))), Close))),
                Paragraph(Text("This is the number of times the rule can fire from s when nothing else happens. It is "
                + "zero when the rule is disabled, and infinite when it is enabled and removes nothing on "
                + "balance. Otherwise the tightest register with a net loss decides."))),
            Definition("firing-count", "firingCount", "The firing count of a rule",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r), Typed(States(I), s))),
                    Indent(Open, Den(r), Neq, Sp, D(0), Sp, Rightarrow, Sp, Fn("firingCount", r, s), Eq,
                        Over(Min, Seq(i, Colon, Sp, At(Den(r), i), Neq, Sp, D(0)), Floor(At(s, i), At(Den(r), i))), Close),
                    Indent(Land, Sp, Paren(Seq(Den(r), Eq, D(0), Sp, Rightarrow, Sp, Fn("firingCount", r, s), Eq, D(0))))),
                Paragraph(Text("The register of the guard with the smallest quotient decides. The value for a zero guard "
                + "is a convention."))),
            Theorem("state-equation", "run_of_firable", "The state equation",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Instance("DecidableEq", J), Typed(Words, w), Typed(States(I), s))),
                    Indent(Fn("Firable", r, w, s), Sp, Rightarrow, Sp, Forall, Sp, i, Sp, InMacro, Sp, I, Comma),
                    Indent(Indent(InZ(At(Fn("run", r, w, s), i)), Eq, At(s, i), Plus,
                        Over(Sum, Seq(j, Sp, InMacro, Sp, J), Seq(Count(j, w), Sp, Cdot, Sp, At(Shift(Sub(r, j)), i)))))), AssessedProvenance.FromLiterature(PetriNets),
                "The state after a firable word depends only on how often each letter occurs. Every "
                + "firing of j contributes its displacement, and only finitely many letters occur, so the "
                + "sum is finite even when J is infinite. No commutation is assumed. For Petri nets this "
                + "identity is known as the state equation.",
                "The word has to be firable. If the rule that removes one unit of A is applied to the zero "
                + "state, nothing happens, while the right side gives -1 at A. This example was checked by "
                + "hand and is not compiled in Lean."),
            Theorem("firing-count-is-the-largest-multiple", "le_firingCount", "The firing count is the largest multiple of the guard below the state",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r)), Sp, Den(r), Neq, Sp, D(0), Sp, Rightarrow, Sp,
                        Forall, Sp, Typed(States(I), s), SemiSpace, Typed(N, n), Comma),
                    Indent(n, Leq, Sp, Fn("firingCount", r, s), Sp, Leftrightarrow, Sp,
                        All(i, I, Seq(n, Sp, Cdot, Sp, At(Den(r), i), Leq, Sp, At(s, i))))), AssessedProvenance.FromRepo(),
                "For a nonzero guard, a number n is at most the smallest quotient exactly when n copies "
                + "of the guard fit into the state. For a zero guard every n satisfies the right side, "
                + "while the firing count is zero by convention."),
            Theorem("capacity-of-a-reduced-rule", "maxFirings_eq_firingCount", "The capacity is the firing count exactly for reduced rules with nonzero guard",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r))),
                    Indent(Paren(Seq(Forall, Sp, s, Sp, InMacro, Sp, States(I), Comma, SemiSpace, Capacity(r), Eq,
                        Fn("firingCount", r, s))), Sp, Leftrightarrow, Sp, Fn("Reduced", r), Sp, Land, Sp,
                        Den(r), Neq, Sp, D(0))), AssessedProvenance.FromRepo(),
                "A reduced rule adds nothing to the registers of its guard. Each firing therefore uses up "
                + "one copy of the guard, and the rule stops when no further copy fits.",
                "Conversely, a rule with zero guard is enabled at the zero state, where its firing count is "
                + "zero. For any other rule take the state d + max(d - a, 0). The rule fires at least twice "
                + "from there. If its firing count is at least two as well, then d is at most max(d - a, 0) "
                + "at every register, so a vanishes wherever d does not."),
            Theorem("maximal-sequences-exist", "exists_maximalWord_or_infiniteFiring", "A maximal firing sequence always exists",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Typed(States(I), s))),
                    Indent(Paren(Some(w, Words, Fn("IsMaximalWord", r, s, w))), Sp, Lor, Sp,
                        Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)), Fn("IsInfiniteFiring", r, s, SigmaLower))))), AssessedProvenance.FromRepo(),
                "Keep firing enabled rules. Either the process stops at a halted state, or it continues "
                + "for ever. This holds for every family of rules."),
            Theorem("firable-words-of-commuting-rules", "firable_iff_count_le", "When the letter counts decide whether a word is firable",
                Rows(
                    Seq(Given(Typed(Type, I, J), Instance("DecidableEq", J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r))),
                    Indent(Open, Forall, Sp, Typed(States(I), s), SemiSpace, Typed(Words, w), Comma, SemiSpace,
                        Fn("Firable", r, w, s), Sp, Leftrightarrow, Sp,
                        All(j, J, Seq(Count(j, w), Leq, Sp, Capacity(Sub(r, j)))), Close),
                    Indent(Leftrightarrow, Sp, Paren(NoInterference))), AssessedProvenance.FromRepo(PetriNets, AbelianNetworks),
                "The left side says that one number for each rule describes all firable words. The right "
                + "side says that the guard of each rule is at most a_j and at most d_j wherever another "
                + "rule j changes the state, so firing one rule never affects whether another is enabled. "
                + "Each rule can then be followed on its own, and it can fire as long as its capacity is "
                + "not used up. In particular every rearrangement of a firable word is firable.",
                "For the converse, compare the words j t and t at a state where j is enabled. By the left "
                + "side they are firable at the same states, so firing j never changes whether t is "
                + "enabled. Testing this at the smallest states that meet both guards before or after the "
                + "firing bounds the guard of t.",
                "When all displacements are nonzero and pairwise different, the right side holds exactly "
                + "when the maps commute pairwise, by the commutation criterion for two guarded rules. "
                + "Commutation alone is not enough. Two copies of the rule that removes one unit of C "
                + "commute, and each has capacity one at the state with a single unit of C, but the word "
                + "that contains both letters is not firable there. The rule that requires one unit of C "
                + "and returns it commutes with the rule that removes one unit of C and has infinite "
                + "capacity at the same state, but it cannot fire after the other rule. These examples were "
                + "checked by hand and are not compiled in Lean.",
                "That the number of firings of each rule is the same under all complete schedules is known "
                + "for abelian networks, and a Petri net in which no enabled transition is ever disabled by "
                + "another is called persistent. The explicit capacities and the converse are derived here."),
            Theorem("maximal-firing-sequences", "maximal_firing_sequences", "All maximal firing sequences of rules that do not interfere",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Instance("DecidableEq", J))),
                    Indent(Paren(NoInterference), Sp, Rightarrow),
                    Indent(Forall, Sp, Typed(States(I), s), Comma),
                    Indent(Open, Total, Lt, Infty, Sp, Rightarrow),
                    Indent(Indent(Not(Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)), Fn("IsInfiniteFiring", r, s, SigmaLower)))))),
                    Indent(Indent(Land, Sp, Paren(All(w, Words, Seq(Fn("IsMaximalWord", r, s, w), Sp, Leftrightarrow, Sp,
                        All(j, J, Seq(Count(j, w), Eq, Capacity(Sub(r, j))))))))),
                    Indent(Indent(Land, Sp, Absolute(SetOf(Seq(w, Sp, InMacro, Sp, Words), Fn("IsMaximalWord", r, s, w))), Sp, Cdot, Sp,
                        Over(Prod, Seq(j, Sp, InMacro, Sp, J), Seq(Capacity(Sub(r, j)), Bang)), Sp, Eq, Sp,
                        Paren(Total), Bang)),
                    Indent(Indent(Land, Sp, Open, Forall, Sp, w, Sp, InMacro, Sp, Words, Comma, SemiSpace,
                        Fn("IsMaximalWord", r, s, w), Sp, Rightarrow, Sp, Absolute(w), Eq, Total, Sp, Land)),
                    Indent(Indent(Indent(Paren(All(i, I, Seq(InZ(At(Fn("run", r, w, s), i)), Eq, At(s, i), Plus,
                        Over(Sum, Seq(j, Sp, InMacro, Sp, J),
                            Seq(Capacity(Sub(r, j)), Sp, Cdot, Sp, At(Shift(Sub(r, j)), i)))))), Close, Close))),
                    Indent(Land, Sp, Open, Total, Eq, Infty, Sp, Rightarrow),
                    Indent(Indent(Paren(All(w, Words, Not(Fn("IsMaximalWord", r, s, w)))), Sp, Land, Sp,
                        Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)), Fn("IsInfiniteFiring", r, s, SigmaLower))), Close))), AssessedProvenance.FromRepo(PetriNets, AbelianNetworks),
                "The hypothesis is the condition from the previous theorem, which holds for all pairwise "
                + "commuting rules with nonzero and pairwise different displacements. Suppose that the "
                + "capacities have a finite sum K. Then every schedule stops, whatever it "
                + "does. The maximal firing sequences are exactly the words in which each rule occurs as "
                + "often as its capacity, so there are K! divided by the product of the factorials of the "
                + "capacities; the formula states this without a division. All of them have length K and "
                + "end in the same state.",
                "If the sum is infinite, no schedule ever stops: a finite firable word uses up only a "
                + "finite part of the supply, so another firing remains possible.",
                "The family may be infinite. When K is finite, only finitely many capacities are nonzero, "
                + "and the sums and the product have finitely many terms different from zero and one "
                + "respectively.",
                "The hypothesis cannot be replaced by commutation. Two copies of the rule that removes one "
                + "unit of C commute, and at the state with a single unit of C their capacities have the "
                + "sum two, but every maximal firing sequence has length one. This example was checked by "
                + "hand and is not compiled in Lean.",
                "Abelian networks show the same pattern: either every schedule can run for ever, or all "
                + "complete schedules process each letter equally often. The explicit letter counts, the "
                + "number of sequences and the final state for guarded rules are derived here.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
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

    private static Formula Words => Fn("List", J);

    private static Formula Empty => Seq(OpenBracket, CloseBracket);

    private static Formula Capacity(Formula rule) => Fn("maxFirings", rule, s);

    private static Formula Total => Over(Sum, Seq(j, Sp, InMacro, Sp, J), Capacity(Sub(r, j)));

    private static Formula NoInterference => Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace,
        j, Neq, Sp, t, Sp, Rightarrow, Sp, All(i, I, Seq(At(Shift(Sub(r, j)), i), Neq, Sp, D(0), Sp, Rightarrow, Sp,
            At(Den(Sub(r, t)), i), Leq, Sp, Minimum(At(Num(Sub(r, j)), i), At(Den(Sub(r, j)), i)))));

    private static Formula Minimum(params Formula[] values) => new Formula.Apply(Min, [.. values]);

    private static Formula Absolute(Formula value) => new Formula.Absolute(value);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula NInf => Join(Cup, N, Seq(OpenBrace, Infty, CloseBrace));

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

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula Over(Formula op, Formula range, Formula body) =>
        Seq(op, Underscore, Grp(range), Sp, body);

    private static Formula Floor(Formula top, Formula bottom) =>
        Seq(Lfloor, Sp, new Formula.Fraction(top, bottom), Sp, Rfloor);

    private static Formula InZ(Formula value) => Seq(Open, value, Colon, Sp, Z, Close);
}
