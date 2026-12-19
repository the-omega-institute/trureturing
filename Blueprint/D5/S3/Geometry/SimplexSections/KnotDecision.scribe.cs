using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.SimplexSections;

internal sealed class KnotDecisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/SimplexSections/KnotDecision";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/marichal2026slicessections");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Derivative signs at the ordered vertex heights determine the location of the maximal parallel simplex section.",
        H("Knot signs locate the maximal simplex section"),
        Blocks(
            Entry("denominator", "denominator", "Lagrange denominator", DescribeRole.Definition, Denominator(),
                "The product runs over every other vertex height. Strict ordering makes every factor nonzero."),
            Entry("profile", "profile", "Signed truncated-power profile", DescribeRole.Definition, Profile(),
                "The left-truncated power is zero below its knot for positive exponent. The section uses exponent n minus one and the normalized derivative uses exponent n minus two."),
            Entry("knot-score", "knotScore", "Score at a knot", DescribeRole.Definition, Score(),
                "Only strictly earlier knots contribute. This finite expression uses the actual vertex heights and exact arithmetic."),
            Describe.Lean(
                DescribeId.Create("knot-decision"),
                DeclarationHandle.Create(Module + ".knot_decision"),
                H("Exact knot hit or adjacent sign change"),
                StatementSource.FromAuthor(Disp(Decision())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write n as m plus three. The scalar profile has a unique strict global maximizer between the first and last interior knots. Throughout the open support, the sign of the normalized derivative gives the side of the maximum, with equality exactly at the maximum. A zero score at an interior knot identifies the exact level. Otherwise the unique adjacent positive-to-negative pair bounds it.")),
                    Paragraph(Text("The first and last interior scores have opposite signs. Lagrange interpolation annihilates the full power sum and gives the right-hand expression. Repeated Rolle steps reduce any two interior zeros to too many zeros in degree one. The slope on each degree-one cell is a nonzero multiple of the highest coefficient of the interpolating polynomial for step data. A drop in degree would leave its nonzero derivative with more roots than its degree allows, because Rolle supplies one root in every gap where the step data agree.")),
                    Paragraph(Text("For Marichal's fixed nonzero normal, take the sorted dot products of that normal with the actual vertices of a full-dimensional simplex. Equation (4.2) identifies intrinsic section volume with the scalar profile times the positive product of the dimension, the Euclidean length of the normal, and the volume of the simplex. That constant preserves the maximizing level. Proposition 4.8 gives the matching critical-point characterization. This literature identification supplies the geometric application to Section 5(a). The Lean statement concerns the scalar profile and the geometric identity is a literature input."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("marichal-2026-simplex-section-knot-interval"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Entry(string id, string name, string title, DescribeRole role, Formula formula, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), role);

    private static Formula V(string name) => F.Id(name);
    private static Formula At(string name, Formula x) => Seq(V(name), Open, x, Close);
    private static Formula Sub(string name, Formula i) => Seq(V(name), Underscore, Grp(i));
    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));
    private static Formula i => V("i");
    private static Formula j => V("j");
    private static Formula n => V("n");
    private static Formula x => V("x");
    private static Formula z => Seq(V("z"), Caret, Grp(Star));
    private static Formula SignFactor => Power(Seq(Open, Minus, D(1), Close), n);
    private static Formula Denominator() =>
        Seq(Sub("D", i), Eq, Prod, Underscore, Grp(Seq(j, Neq, Sp, i)), Open,
            Sub("c", i), Minus, Sub("c", j), Close);
    private static Formula Profile() =>
        Seq(Sub("P", V("p")), Open, x, Close, Eq, SignFactor, Sum,
            Underscore, Grp(Seq(i, Eq, D(0))), Caret, Grp(n),
            new Formula.Fraction(Power(Seq(Max, Open, x, Minus, Sub("c", i), Comma, D(0), Close),
                V("p")), Sub("D", i)));
    private static Formula Score() =>
        Seq(Sub("K", Seq(V("p"), Comma, j)), Eq, SignFactor, Sum, Underscore, Grp(Seq(i, Lt, j)),
            new Formula.Fraction(Power(Seq(Open, Sub("c", j), Minus, Sub("c", i), Close), V("p")),
                Sub("D", i)));
    private static Formula Decision()
    {
        Formula f = At("F", x), s = At("S", x);
        Formula score = Sub("K", Seq(n, Minus, D(2), Comma, j));
        Formula nextScore = Sub("K", Seq(n, Minus, D(2), Comma, j, Plus, D(1)));
        return new Formula.Aligned([
            Seq(n, Geq, Sp, D(3), Comma, Sp, D(0), Leq, Sp, i, Lt, j, Leq, Sp, n, Implies, Sp, Sub("c", i), Lt, Sub("c", j), Comma, Sp,
                V("S"), Eq, Sub("P", Seq(n, Minus, D(1))), Comma, Sp,
                V("F"), Eq, Sub("P", Seq(n, Minus, D(2))), Comma),
            Seq(V("S"), Apos, Open, x, Close, Eq, Open, n, Minus, D(1), Close, f, Comma, Sp,
                At("F", Sub("c", j)), Eq, Sub("K", Seq(n, Minus, D(2), Comma, j)), Comma),
            Seq(Exists, Sp, z, InMacro, Sp, Open, Sub("c", D(1)), Comma, Sub("c", Seq(n, Minus, D(1))),
                Close, Comma, Sp, Forall, Sp, x, Neq, Sp, z, Comma, Sp, s, Lt, At("S", z), Comma),
            Seq(Sub("c", D(0)), Lt, x, Lt, Sub("c", n), Implies, Sp, Sp,
                Open, f, Gt, D(0), Iff, Sp, x, Lt, z, Close, Land, Sp,
                Open, f, Eq, D(0), Iff, Sp, x, Eq, z, Close, Land, Sp,
                Open, f, Lt, D(0), Iff, Sp, z, Lt, x, Close, Comma),
            Seq(Open, Exists, Bang, Sp, j, Comma, Sp, D(0), Lt, j, Lt, n, Land, Sp, score, Eq, D(0), Close,
                Lor, Sp, Open, Exists, Bang, Sp, j, Comma, Sp, D(0), Leq, Sp, j, Lt, n, Land, Sp,
                score, Gt, D(0), Land, Sp, nextScore, Lt, D(0), Close)
        ]);
    }
}
