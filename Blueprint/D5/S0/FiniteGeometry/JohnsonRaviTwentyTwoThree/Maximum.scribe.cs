using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree;

internal sealed class JohnsonRaviTwentyTwoThreeMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained maxima for twenty-two and twenty-three shifts at every residue.",
        H("Johnson–Ravi's twenty-two- and twenty-three-shift maxima"),
        Blocks(
            Maximum("twentytwo", "Twenty-two shifts", D(2, 2), D(5),
                "For fixed B, zero is a largest overlap and the nonzero overlaps come in equal "
                + "opposite pairs. The sum of the twenty-two largest overlaps is the mean of "
                + "the corresponding sums for twenty-one and twenty-three shifts. The proposed "
                + "values have the same midpoint relation, so the two odd-shift bounds give the upper bound."),
            Maximum("twentythree", "Twenty-three shifts", D(2, 3), D(4),
                "A greedy set uses zero and eleven opposite pairs. Deleting a pair applies the "
                + "twenty-one-shift maximum and bounds each directional loss in a strict violation. "
                + "The rank-three bound uses the four omitted cube shifts. Once a pair leaves "
                + "the cube, the horizontal-prefix and transverse loss inequalities constrain the "
                + "occupancies of actual fibers. At cyclic distance at most nine, first pass to the "
                + "complement when the original residue is at least 14. Discarding full 81-point "
                + "fibers then reduces the bound to the square of the normalized residue. At larger "
                + "distances, the unique partial fiber is handled by the normalized slice profiles, "
                + "nested-slice bounds, and simultaneous axial bounds from coordinate compression."))));

    private static DocumentBlock.Describe Maximum(string suffix, string title, Formula shifts,
        Formula correction, string argument) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-shift-maximum-" + suffix),
            DeclarationHandle.Create(Module + ".result_" + suffix),
            H(title),
            StatementSource.FromAuthor(Disp(ResultFormula(shifts, correction))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "For every natural n at least four and natural t below 3^n, take finite subsets "
                    + "A and B of the ternary vector space with the displayed sizes. CountTriples(A,B) "
                    + "counts ordered triples (a,b,b') in A times B times B with a+b=b'. Write r for "
                    + "t modulo 27 and use truncated subtraction. IsGreatest includes an attaining "
                    + "pair of sets and an upper bound for every admissible pair. The published "
                    + "range has positive t and nonzero r. At residue zero the maximum is the shift "
                    + "count times t, including t = 0.")),
                Paragraph(Text(argument)),
                Paragraph(Text(
                    "For attainment, take the indicated number of initial cube shifts in base-three "
                    + "order. Fill complete cube cosets and use the first r points of one further "
                    + "coset. For s shifts, each complete coset contributes 27s and the partial "
                    + "coset contributes r² − (27 − s)c, where c = max(0, r − 9, 2r − 27)."))),
            DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula(Formula shifts, Formula correction)
    {
        Formula n = F.Id("n"), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, shifts, Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(shifts, Parenthesized(Seq(t, Sp, Minus, Sp, r)), Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, correction,
            Call("max", D(0), Call("max", Seq(r, Sp, Minus, Sp, D(9)),
                Seq(D(2), r, Sp, Minus, Sp, D(2, 7)))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
