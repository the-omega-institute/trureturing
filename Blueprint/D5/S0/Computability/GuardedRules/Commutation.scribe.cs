using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class CommutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/Commutation.";

    private static readonly Formula
        I = F.Id("I"), J = F.Id("J"), i = F.Id("i"), j = F.Id("j"),
        q = F.Id("q"), r = F.Id("r"), s = F.Id("s"), t = F.Id("t");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two guarded counter rules commute exactly when one is trivial, both make the same change under the same guard, or neither can touch the guard of the other.",
        H("Commuting Guarded Counter Rules"),
        Blocks(
            Paragraph(Text("A register is a counter that holds a natural number, and a state s assigns a number to "
                + "every register, with finitely many nonzero entries. A guarded rule consists of two such "
                + "vectors, a and d. It may fire when every register i holds at least d(i), and firing it "
                + "removes d and adds a. This is one reaction of a chemical reaction network, one "
                + "transition of a Petri net, or one fraction of a program in Conway's language FRACTRAN, "
                + "where the entries are the exponents in a prime factorization.")),
            Paragraph(Text("Below, two rules are compared as maps on states: a rule that may not fire leaves the "
                + "state unchanged. The question is when the order of two rules is irrelevant from every "
                + "state.")),
            Definition("guarded-rule", "Rule", "Guarded rules",
                Rows(Seq(Given(Typed(Type, I)), Sp, Rule(I), Eq, States(I), Sp, Times, Sp, States(I))),
                Paragraph(Text("A rule r is a pair of finitely supported vectors, written (a_r, d_r). The first is "
                + "added, and the second is the guard, which is required and then removed. The displacement "
                + "of r is the integer change that one firing causes at each register, written with the "
                + "letter delta.")),
                new DocumentBlock.DisplayFormula(Rows(Seq(Given(Typed(Type, I), Typed(Rule(I), r)), Sp, All(i, I, Seq(
                    At(Shift(r), i), Eq, InZ(At(Num(r), i)), Minus, InZ(At(Den(r), i))))))),
                Paragraph(Text("The rule acts on all states by a map T_r. The comparison of d_r with s is meant at every "
                + "register, and a state in which the guard is missing is a fixed point.")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r), Typed(States(I), s))),
                    Indent(Paren(Seq(Den(r), Leq, Sp, s, Sp, Rightarrow, Sp, At(Map(r), s), Eq,
                        s, Minus, Den(r), Plus, Num(r)))),
                    Indent(Land, Sp, Paren(Seq(Not(Paren(Seq(Den(r), Leq, Sp, s))), Sp, Rightarrow, Sp,
                        At(Map(r), s), Eq, s))))),
                Paragraph(Text("A rule is reduced when no register is both required and refilled. For fractions this "
                + "means lowest terms.")),
                new DocumentBlock.DisplayFormula(Rows(Seq(Given(Typed(Type, I), Typed(Rule(I), r)), Sp, Fn("Reduced", r), Sp, Leftrightarrow, Sp,
                    All(i, I, Seq(At(Num(r), i), Sp, Cdot, Sp, At(Den(r), i), Eq, D(0))))))),
            Theorem("guarded-rules-commute", "commute_iff", "Commuting maps of two guarded rules",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r, q))),
                    Seq(Commutes(r, q), Sp, Leftrightarrow),
                    Indent(Paren(Seq(Shift(r), Eq, D(0), Sp, Lor, Sp, Shift(q), Eq, D(0)))),
                    Indent(Lor, Sp, Paren(Seq(Shift(r), Eq, Shift(q), Sp, Land, Sp,
                        All(i, I, Seq(At(Shift(r), i), Neq, Sp, D(0), Sp, Rightarrow, Sp,
                            At(Den(r), i), Eq, At(Den(q), i)))))),
                    Indent(Lor, Sp, Open, Paren(Untouched(r, q))),
                    Indent(Indent(Land, Sp, Paren(Untouched(q, r)), Close))), AssessedProvenance.FromRepo(),
                "The maps commute in exactly three situations. One rule never changes a state. Or both "
                + "rules cause the same change and have the same guard wherever something changes. Or each "
                + "rule keeps away from the guard of the other: at every register that r changes, the guard "
                + "of q is at most the smaller of a_r and d_r, so firing r can neither enable nor disable "
                + "q, and the same holds with the roles exchanged.",
                "In the third situation neither rule influences whether the other may fire, and the two "
                + "changes add up in either order. For the converse, suppose that firing r can enable or "
                + "disable q. Choose a state that meets the guards with nothing to spare at the register "
                + "responsible. There one order fires q and the other does not, and the two results agree "
                + "only in the first two situations.",
                "The set of registers may be infinite, and the rules need not be reduced."),
            Definition("guarded-rule-conflict-set", "conflictSet", "Registers at which two rules interfere",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r, q)), Sp, Fn("conflictSet", r, q), Eq),
                    Indent(OpenBrace, i, Sp, InMacro, Sp, I, Sp, Mid, Sp, Paren(Both(Den(r), Den(q))),
                        Sp, Lor, Sp, Paren(Both(Num(r), Den(q))), Sp, Lor, Sp,
                        Paren(Both(Num(q), Den(r))), CloseBrace)),
                Paragraph(Text("A register belongs to the conflict set when both guards need it, or when one rule "
                + "refills what the other needs. Two rules that merely add to the same register do not "
                + "interfere."))),
            Theorem("reduced-guarded-rules-commute", "commute_iff_of_reduced", "Reduced rules commute when they are equal or never interfere",
                Rows(
                    Seq(Given(Typed(Type, I), Typed(Rule(I), r, q)), SemiSpace, Fn("Reduced", r), Sp, Rightarrow, Sp, Fn("Reduced", q), Sp, Rightarrow),
                    Indent(Open, Commutes(r, q), Sp, Leftrightarrow, Sp, r, Eq, q, Sp, Lor, Sp,
                        Fn("conflictSet", r, q), Eq, Emptyset, Close),
                    Indent(Land, Sp, Open, r, Neq, Sp, q, Sp, Rightarrow, Sp, Forall, Sp, i, Sp, InMacro, Sp,
                        Fn("conflictSet", r, q), Comma),
                    Indent(Indent(Twice(r, q), Sp, Neq, Sp, Twice(q, r), Close))), AssessedProvenance.FromRepo(),
                "Here e_i is the state with a single one, at the register i. For reduced rules the "
                + "criterion becomes a disjointness condition: different rules commute exactly when no "
                + "guard meets the other guard or the other numerator.",
                "The second part names one state that decides. If i is a register of interference, take "
                + "the sum of the two guards and lower it by one at i. If both guards need i, only the rule "
                + "applied first can fire. If the numerator of one rule meets the guard of the other at i, "
                + "the second rule can fire only after the first one.",
                "Both rules must be reduced. The rule that requires one unit of C and returns it never "
                + "changes a state, so it commutes with the rule that removes one unit of C, although the "
                + "two rules are different and both guards need C. This example was checked by hand and is "
                + "not compiled in Lean."),
            Definition("separated-guarded-rules", "Separated", "Separated families",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r)), Sp, Fn("Separated", r), Sp, Leftrightarrow),
                    Indent(Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace,
                        j, Neq, Sp, t, Sp, Rightarrow, Sp, All(i, I, Not(Paren(Both(Den(Sub(r, j)), Den(Sub(r, t))))))))),
                    Indent(Land, Sp, Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace,
                        All(i, I, Not(Paren(Both(Den(Sub(r, j)), Num(Sub(r, t)))))))))),
                Paragraph(Text("In a separated family every register is needed by at most one rule, and no rule refills "
                + "a register that some rule needs. The second condition includes the case of one rule with "
                + "itself."))),
            Theorem("separated-families-are-commuting-families", "separated_iff", "Separated families are the commuting families",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r))),
                    Indent(Fn("Separated", r), Sp, Leftrightarrow, Sp,
                        Paren(All(j, J, Fn("Reduced", Sub(r, j)))), Sp, Land, Sp, Paren(AllCommute(J))),
                    Indent(Indent(Land, Sp, Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace,
                        j, Neq, Sp, t, Sp, Rightarrow, Sp, Sub(r, j), Eq, Sub(r, t), Sp, Rightarrow, Sp,
                        Den(Sub(r, j)), Eq, D(0)))))), AssessedProvenance.FromRepo(),
                "For a family of rules, finite or infinite, the supports alone decide: the family is "
                + "separated exactly when all rules are reduced, any two of them commute, and only rules "
                + "with zero guard are listed more than once. If all guards are nonzero, the last condition "
                + "says that the rules are pairwise different.",
                "From left to right, a rule listed twice needs each register of its guard twice, so its "
                + "guard is zero. From right to left, apply the criterion for two reduced rules to each "
                + "pair, and use reducedness for a rule with itself."))));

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

    private static Formula Untouched(Formula rule, Formula other) => All(i, I, Seq(
        At(Shift(rule), i), Neq, Sp, D(0), Sp, Rightarrow, Sp,
        At(Den(other), i), Leq, Sp, Minimum(At(Num(rule), i), At(Den(rule), i))));

    private static Formula Both(Formula left, Formula right) => Seq(
        At(left, i), Neq, Sp, D(0), Sp, Land, Sp, At(right, i), Neq, Sp, D(0));

    private static Formula Twice(Formula first, Formula second) => At(Map(first),
        At(Map(second), Seq(Den(r), Plus, Den(q), Minus, Sub(F.Id("e"), i))));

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

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Given(params Formula[] binders) => Seq(Forall, Sp, Seq(binders), Comma);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula InZ(Formula value) => Seq(Open, value, Colon, Sp, Z, Close);

    private static Formula Minimum(params Formula[] values) => new Formula.Apply(Min, [.. values]);

    private static Formula Commutes(Formula left, Formula right) =>
        Seq(Map(left), Sp, Circ, Sp, Map(right), Eq, Map(right), Sp, Circ, Sp, Map(left));

    private static Formula AllCommute(Formula names) => Seq(
        Forall, Sp, F.Id("j"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, names, Comma, SemiSpace,
        F.Id("j"), Neq, Sp, F.Id("t"), Sp, Rightarrow, Sp,
        Commutes(Sub(F.Id("r"), F.Id("j")), Sub(F.Id("r"), F.Id("t"))));
}
