using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Sumfree;

internal sealed class GreedyThreeSumfreeBoundaryClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Automata/vanberkelbosma2026sumfree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict boundary family has an exact range and least periodic parameters.",
        H("Exact periodicity of the three-seed boundary family"),
        Blocks(
            Paragraph(Text(
                "Conjecture 4 in [arXiv:2609.16843v2, Section 1, printed p. 3](https://arxiv.org/pdf/2609.16843v2#page=3) "
                + "concerns the strict greedy sequences with seeds 1, d−1, and 2d−1 for d at least 3. "
                + "It asserts eventual periodicity for every d at least 3 and proposes the least parameters "
                + "(d+3, d, 8d−1) except at d = 3 and d = 5. The classification proves periodicity "
                + "throughout the family and computes the corrected minima. "
                + "The general folklore conjecture is Conjecture 4 in v1 and Conjecture 5 in v2. "
                + "At d = 4 the printed parameters are (7, 4, 31), while the least parameters are (7, 3, 27). "
                + "The shift 31 fails at arbitrarily large positions. For every j ≥ 0, 29 + 27j is present "
                + "and 60 + 27j is absent. The three tail residues modulo 27 are 2, 8, and 9, "
                + "whereas 60 has residue 6. Every positive eventual shift is a multiple of 27. "
                + "For d ≥ 6, the least shift 8d−3 also fails to divide the printed shift 8d−1. "
                + "[Earlier d = 4 counterexample](https://github.com/the-omega-institute/trureturing/issues/37695)")),
            Node("gap", "First differences",
                "Index zero is the difference between the first and second entries.", DescribeRole.Definition),
            Node("ExactPeriods", "All positive periods and gap onsets",
                "An increasing enumeration of the range has period P from gap index K precisely "
                + "when K is at least k and p divides P, for every positive P. A positive shift q "
                + "eventually preserves membership precisely when m divides q. From entry index k, "
                + "advancing by p entries increases the value by m.", DescribeRole.Definition),
            Node("correctedRange", "The initial entries and repeated blocks",
                "Write C(d) for the following set. For d at least 6 the head is {1,d−1,4d−1} together with the closed interval "
                + "[2d−1,3d−2]. The tail contains every positive-index translate of [2d−2,3d−3] "
                + "by multiples of 8d−3. In the three exceptional cases the head is followed "
                + "by every nonnegative translate of the listed first block by its modulus.",
                DescribeRole.Definition),
            Paragraph(Text("For d = 3 the head is 1, 2, 5, 6, 7 and the first block is 11. "
                + "For d = 4 the head is 1, 3, 7, 8, 9, 10, 15 and the first block is 29, 35, 36. "
                + "For d = 5 the head is 1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79 "
                + "and the first block is 80, 81, 114, 115, 116, 123, 149, 150, 158, 176.")),
            Node("preperiod", "Least first-difference preperiod",
                "Write k(d) for 5 at d = 3, 13 at d = 5, and d+3 otherwise.", DescribeRole.Definition),
            Node("period", "Least first-difference period",
                "The values of p(d) at d = 3, 4, 5 are respectively 1, 3, 10. For d at least 6 the value is d.",
                DescribeRole.Definition),
            Node("leastModulus", "Least characteristic modulus",
                "The values of m(d) at d = 3, 4, 5 are respectively 5, 27, 104. For d at least 6 the value is 8d−3.",
                DescribeRole.Definition),
            Node("classification", "The exact strict greedy classification",
                "Above the third seed, sums of three distinct members fill precisely the complement "
                + "of the proposed range. For d at least 6, triples in the head give the initial gaps. "
                + "Two head terms plus one tail term cover every later gap, and sums with more tail "
                + "terms stay in those gaps. In the small cases, finite witnesses for omitted values "
                + "extend by shifting the largest tail summand. The unique largest gap fixes its "
                + "phase under every eventual gap period. The preceding gap differs from the "
                + "corresponding cyclic gap and excludes every earlier onset. A membership shift "
                + "carries consecutive entries to consecutive entries and hence induces a gap period. "
                + "The proved claim refers to the eventual-periodicity clause of Conjecture 4. "
                + "Taking q = m in ExactPeriods gives a positive eventual membership shift for each d ≥ 3.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("van-berkel-bosma-2609-16843v2-conjecture-4-eventual-periodicity"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create("greedy-three-boundary-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            StatementSource.FromAuthor(Disp(FormulaFor(name))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role, resolution);

    private static Formula FormulaFor(string name)
    {
        var d = FormulaDsl.Id("d");
        var z = FormulaDsl.Id("z");
        var i = FormulaDsl.Id("i");
        var s = FormulaDsl.Id("s");
        var a = FormulaDsl.Id("A");
        var k = FormulaDsl.Id("k");
        var p = FormulaDsl.Id("p");
        var m = FormulaDsl.Id("m");
        var range = Call("S", D(1), Bin(d, "-", D(1)), d);
        return name switch
        {
            "gap" => Seq(Binder(Forall, Arrow(Nat(), Nat()), s), Binder(Forall, Nat(), i),
                Rel(Call("gap", s, i), Eq, Bin(At(s, Bin(i, "+", D(1))), "-", At(s, i)))),
            "ExactPeriods" => ExactPeriodsFormula(a, k, p, m, s, i, z),
            "correctedRange" => Seq(Binder(Forall, Nat(), d, z),
                Rel(Call(name, d, z), Leftrightarrow, Rel(z, InMacro, Call("C", d)))),
            "preperiod" => Seq(Binder(Forall, Nat(), d), Rel(Call(name, d), Eq, Call("k", d))),
            "period" => Seq(Binder(Forall, Nat(), d), Rel(Call(name, d), Eq, Call("p", d))),
            "leastModulus" => Seq(Binder(Forall, Nat(), d), Rel(Call(name, d), Eq, Call("m", d))),
            "classification" => Seq(Binder(Forall, Nat(), d), Rel(D(3), Le, d), Sp, Implies, Sp,
                Parenthesized(Rel(
                    Parenthesized(Seq(Binder(Forall, Nat(), z), Rel(At(range, z), Leftrightarrow,
                        Call("correctedRange", d, z)))),
                    Land,
                    Call("ExactPeriods", range, Call("preperiod", d), Call("period", d), Call("leastModulus", d))))),
            _ => throw new ArgumentException("Unknown declaration.", nameof(name))
        };
    }

    private static Formula ExactPeriodsFormula(Formula a, Formula k, Formula p, Formula m,
        Formula s, Formula i, Formula z)
    {
        var bigK = FormulaDsl.Id("K");
        var bigP = FormulaDsl.Id("P");
        var q = FormulaDsl.Id("q");
        var n = FormulaDsl.Id("N");
        var enumRange = Seq(Binder(Forall, Nat(), z),
            Rel(At(a, z), Leftrightarrow,
                Parenthesized(Seq(Binder(Exists, Nat(), i), Rel(At(s, i), Eq, z)))));
        var gapPeriod = Seq(Binder(Forall, Nat(), bigK, bigP), Rel(D(0), Lt, bigP), Sp, Implies, Sp,
            Parenthesized(Rel(Parenthesized(Seq(Binder(Forall, Nat(), i), Rel(bigK, Le, i), Sp, Implies, Sp,
                    Rel(Call("gap", s, Bin(i, "+", bigP)), Eq, Call("gap", s, i)))),
                Leftrightarrow, Parenthesized(Rel(Rel(k, Le, bigK), Land, Rel(p, Mid, bigP))))));
        var characteristic = Seq(Binder(Forall, Nat(), q), Rel(D(0), Lt, q), Sp, Implies, Sp,
            Parenthesized(Rel(Parenthesized(Seq(Binder(Exists, Nat(), n), Call("PeriodFrom", a, q, n))),
                Leftrightarrow, Rel(m, Mid, q))));
        var advance = Seq(Binder(Forall, Nat(), i), Rel(k, Le, i), Sp, Implies, Sp,
            Rel(At(s, Bin(i, "+", p)), Eq, Bin(At(s, i), "+", m)));
        return Seq(Binder(Forall, Arrow(Nat(), FormulaDsl.Id("Prop")), a), Binder(Forall, Nat(), k, p, m),
            Rel(Call("ExactPeriods", a, k, p, m), Leftrightarrow, Parenthesized(Seq(
                Rel(D(0), Lt, k), Sp, Land, Sp, Rel(D(0), Lt, p), Sp, Land, Sp, Rel(D(0), Lt, m), Sp, Land, Sp,
                Parenthesized(Seq(Binder(Exists, Arrow(Nat(), Nat()), s), Call("StrictMono", s), Sp, Land, Sp,
                    Parenthesized(enumRange), Sp, Land, Sp, Parenthesized(gapPeriod), Sp, Land, Sp,
                    Parenthesized(characteristic), Sp, Land, Sp, Parenthesized(advance)))))));
    }

    private static Formula Binder(Formula quantifier, Formula type, params Formula[] names)
    {
        var items = new List<Formula> { quantifier, Sp };
        foreach (var name in names)
            items.AddRange([name, Sp]);
        items.AddRange([Colon, Sp, type, Comma, Sp]);
        return Seq([.. items]);
    }

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
    private static Formula Nat() => Seq(Mathbb, Grp(FormulaDsl.Id("N")));
    private static Formula Arrow(Formula x, Formula y) => Rel(x, To, y);
    private static Formula Rel(Formula x, Formula symbol, Formula y) => Seq(x, Sp, symbol, Sp, y);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id(name))), [.. args]);
    private static Formula At(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula Bin(Formula x, string op, Formula y) =>
        new Formula.Binary(x, op == "+" ? FormulaBinaryOperator.Add : FormulaBinaryOperator.Subtract, y);
}
