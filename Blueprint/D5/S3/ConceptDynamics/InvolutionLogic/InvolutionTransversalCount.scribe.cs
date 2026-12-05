using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.InvolutionLogic;

internal sealed class InvolutionTransversalCountDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An involution has no orbit transversal if it fixes a point; otherwise it has "
            + "2^(n/2) on n points and 2^|X| on an infinite type.",
        H("Involution Transversal Count"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-transversal-count"),
                DeclarationHandle.Create(Prefix + "nat_card_orbitTransversal_eq"),
                H("Orbit transversals of an involution on a finite type"),
                StatementSource.FromAuthor(FiniteFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "An orbit transversal of J is a set S such that J(x) lies in S exactly "
                            + "when x does not. A fixed point x would have to lie in S and outside "
                            + "S at once, so an involution with a fixed point has no transversal "
                            + "and the count is 0.")),
                    Paragraph(Text(
                        "Without fixed points every orbit of the involution has exactly two "
                            + "points. A well-order of X selects the smaller end of every orbit; "
                            + "these ends form a reference transversal R. A transversal S is "
                            + "determined by the set of points of R that it keeps, because off R "
                            + "the point J(x) lies in R and x lies in S exactly when J(x) does "
                            + "not. Every subset of R arises in this way, so transversals "
                            + "correspond bijectively to subsets of R.")),
                    Paragraph(Text(
                        "The involution maps R bijectively onto its complement, so X has "
                            + "exactly twice as many points as R. Hence the number of points n "
                            + "is even, R has n/2 points, and there are 2^(n/2) transversals. "
                            + "For the eight vertices of the three-cube with the antipodal map "
                            + "this gives 2^4 = 16 transversals; on two points with the swap it "
                            + "gives 2.")),
                    Paragraph(Text(
                        "Involutivity cannot be dropped. On the integers modulo 4 the map "
                            + "x to x + 1 has no fixed point, but a transversal is determined by "
                            + "whether it contains 0, so there are at most two transversals "
                            + "rather than 2^2 = 4. Finiteness cannot be "
                            + "dropped from this form: on the natural numbers times the Booleans, "
                            + "with the involution that flips the Boolean coordinate, the "
                            + "transversals form an infinite set, whose natural-number "
                            + "cardinality is 0, while the right-hand side is 2^0 = 1. "
                            + "Infinite carriers are covered by the cardinal form below.")),
                    Paragraph(Text(
                        "No decidability instance is assumed; the condition of the "
                            + "conditional is decided classically."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("infinite-transversal-count"),
                DeclarationHandle.Create(Prefix + "mk_orbitTransversal_eq_of_infinite"),
                H("Orbit transversals of an involution on an infinite type"),
                StatementSource.FromAuthor(InfiniteFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The fixed-point case is the same as for finite types. Without fixed "
                            + "points there are again 2^|R| transversals, one for each subset of "
                            + "the reference transversal R, and X splits into R and its image "
                            + "under the involution, so |X| = |R| + |R|.")),
                    Paragraph(Text(
                        "For infinite X the set R is infinite, so |R| + |R| = |R| = |X| and "
                            + "the transversals are exactly as many as the subsets of X.")),
                    Paragraph(Text(
                        "Neither hypothesis can be dropped. On the natural numbers times the "
                            + "integers modulo 3, the map (n, k) to (n, k + 1) has no fixed point, "
                            + "but it is not an involution and has no transversal: along the "
                            + "cycle (0, 0), (0, 1), (0, 2) membership would have to alternate "
                            + "around a cycle of odd length. The count is 0, while 2^|X| is "
                            + "nonzero. On the two Booleans the swap is a fixed-point-free "
                            + "involution of a finite type with 2 transversals, while "
                            + "2^|X| = 4.")),
                    Paragraph(Text(
                        "Together with the finite form, this determines the number of orbit "
                            + "transversals of every involution of every type."))),
                DescribeRole.Theorem))));

    private static Formula Name(params string[] parts)
    {
        var items = new List<Formula>();
        foreach (var part in parts)
        {
            if (items.Count > 0) items.Add(Dot);
            items.Add(F.Id(part));
        }

        return Seq(Operatorname, Sp, Grp(items.ToArray()));
    }

    private static Formula Apply(Formula function, params Formula[] arguments)
    {
        var items = new List<Formula> { function, Open };
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index > 0) items.AddRange([Comma, Sp]);
            items.Add(arguments[index]);
        }

        items.Add(Close);
        return Seq(items.ToArray());
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        Apply(Name(name), arguments);

    private static Formula Typed(Formula value, Formula type) => Seq(value, Colon, Sp, type);

    private static Formula TextWord(string value) => Seq(F.Text, Grp(F.Id(value)));

    private static Formula Conditional(
        Formula condition, Formula whenTrue, Formula whenFalse) =>
        Seq(TextWord("if"), Sp, condition, Sp,
            TextWord("then"), Sp, whenTrue, Sp,
            TextWord("else"), Sp, whenFalse);

    private static Formula Binders(Formula carrier, Formula involution, string sizeClass) =>
        Seq(
            Forall, Sp, Typed(carrier, Name("Type")), Comma, Sp,
            OpenBracket, Call(sizeClass, carrier), CloseBracket, Comma, Sp,
            Typed(involution, Seq(carrier, Sp, To, Sp, carrier)), Comma, Sp);

    private static Formula Transversals(Formula carrier, Formula involution)
    {
        Formula set = F.Id("S");
        return Seq(
            OpenBrace, Typed(set, Call("Set", carrier)), Sp, Slash, Slash, Sp,
            Call("OrbitTransversal", involution, set), CloseBrace);
    }

    private static Formula FixedPoint(Formula carrier, Formula involution)
    {
        Formula point = F.Id("x");
        return Seq(
            Open, Exists, Sp, Typed(point, carrier), Comma, Sp,
            Apply(involution, point), Sp, Eq, Sp, point, Close);
    }

    private static Formula Statement(
        string sizeClass, Formula count, Formula exponent)
    {
        Formula carrier = F.Id("X");
        Formula involution = F.Id("J");
        return Disp(Seq(
            Binders(carrier, involution, sizeClass),
            Call("Involutive", involution), Sp, Rightarrow, Sp,
            Apply(count, Transversals(carrier, involution)), Sp, Eq, Sp,
            Conditional(
                FixedPoint(carrier, involution),
                D(0),
                Seq(D(2), Caret, Grp(exponent))),
            Dot));
    }

    private static Formula FiniteFormula()
    {
        Formula carrier = F.Id("X");
        return Statement(
            "Finite",
            Name("Nat", "card"),
            Seq(Apply(Name("Nat", "card"), carrier), Sp, Slash, Sp, D(2)));
    }

    private static Formula InfiniteFormula()
    {
        Formula carrier = F.Id("X");
        return Statement(
            "Infinite",
            Name("Cardinal", "mk"),
            Apply(Name("Cardinal", "mk"), carrier));
    }
}
