using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPositiveScaleIndependenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence.";
    private static Formula PositiveReal => Seq(Mathbb, Grp(F.Id("R")), Underscore, Grp(Gt, D(0)));
    private static Formula Rho => Seq(F.Id("rho"), Underscore, Grp(F.Id("a")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first active jump separates every finite relation among positive real Nyman scales.",
        H("Independence at arbitrary positive real scales"),
        Blocks(
            Paragraph(Text(
                "The carrier is the existing complex L2 space on the positive half-line with "
                + "Lebesgue measure. A scale is any strictly positive real number; no rationality "
                + "or arithmetic condition on ratios is imposed. The fractional-part family "
                + "extends the real-dilation Nyman family described by Baez-Duarte. The proof "
                + "below uses its literal representative and does not invoke a density criterion.")),
            Describe.Lean(
                DescribeId.Create("nyman-positive-scale-source"),
                DeclarationHandle.Create(Prefix + "source"),
                H("The positive-scale source vector"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("a"), InMacro, Sp, PositiveReal, Comma, Sp,
                    Rho, Eq, OpenBracket, F.Id("x"), Mapsto, Sp,
                    Operatorname, Grp(F.Id("fract")), Open,
                    Frac, Grp(D(1)), Grp(F.Id("a"), F.Id("x")), Close, CloseBracket, Underscore,
                    Grp(F.Id("L"), Caret, Grp(D(2)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The brackets denote the L2 equivalence class on the positive half-line. The squared absolute value of the representative "
                    + "is bounded by one on (0,1/a] and equals 1/(a*x)^2 on (1/a,infinity), "
                    + "so both pieces are integrable. At a at least one the definition uses the "
                    + "existing realSourceVector directly; it therefore preserves that source "
                    + "realization and its natural-parameter specialization."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nyman-positive-scale-independent"),
                DeclarationHandle.Create(Prefix + "positive_scale_linearIndependent"),
                H("Linear independence of all positive scales"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("LinearIndependent")), Underscore,
                    Grp(Mathbb, Grp(F.Id("C"))), Sp,
                    Open, Rho, Close, Underscore, Grp(F.Id("a"), InMacro, Sp, PositiveReal)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Linear independence means that every finite complex relation has all "
                    + "coefficients zero. Suppose a relation vanishes as an L2 class and has a "
                    + "nonempty coefficient support. Let a0 be its least active scale and put "
                    + "S=sum c_a/a. On x>1/a0 the representative is S/x. A finite open tail "
                    + "interval has positive measure, so almost-everywhere vanishing forces S=0.")),
                    Paragraph(Text(
                    "Take b to be the minimum of 2*a0 and all other active scales. Then "
                    + "a0<b<=2*a0. On the open interval (1/b,1/a0), only the a0 term has "
                    + "crossed its first integer quotient: the relation is S/x-c_a0. This "
                    + "interval also has positive measure, forcing c_a0=0 and contradicting "
                    + "its active status. Prescribed endpoint evaluations of L2 classes are "
                    + "never used; each interval supplies a point where the literal representative "
                    + "satisfies the almost-everywhere relation.")),
                    Paragraph(Text(
                    "Strict positivity excludes the zero function at scale zero, and distinct "
                    + "indices in the positive-real subtype exclude duplicate scales. The theorem "
                    + "is qualitative: it supplies neither a uniform lower Gram eigenvalue nor "
                    + "the 75/pi^2 coercivity estimate, density, or an independent proof of RH."))),
                DescribeRole.Theorem)),
        edges: new DocumentEdge[] {
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanHalflineMellinKernel"))
        }));
}
