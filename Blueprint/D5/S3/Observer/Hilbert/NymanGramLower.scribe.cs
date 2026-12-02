using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanGramLowerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/NymanGramLower.";
    private static Formula N => F.Id("N");
    private static Formula K => F.Id("k");
    private static Formula C => F.Id("c");
    private static Formula Sub(string name, Formula index) => Seq(F.Id(name), Underscore, Grp(index));
    private static Formula Sq(Formula value) => Seq(value, Caret, Grp(D(2)));
    private static Formula Synthesis => Seq(Sub("T", N), Open, C, Close);
    private static Formula Statement => Seq(
        Forall, Sp, N, InMacro, Mathbb, Grp(N), Comma, Sp,
        Forall, Sp, C, InMacro, CoefficientSpace, Comma, Sp,
        Sum, Underscore, Grp(K, Eq, D(1)), Caret, Grp(N),
        Sq(Seq(Lvert, Frac, Grp(Sub("c", K)), Grp(K), Rvert)), Le,
        Sq(Seq(Open, D(3), Plus, Sqrt, Grp(D(2)), Close)),
        Sq(Sub("H", N)), Sq(Seq(Vert, Sp, Synthesis, Vert)));

    private static Formula CoefficientSpace => Seq(Mathbb, Grp(F.Id("C")), Caret, Grp(N));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent reciprocal-cell averages give a weighted lower bound for finite Nyman synthesis.",
        H("Weighted Nyman Gram lower bound"),
        Blocks(
            Paragraph(Text(
                "Use complex L2 on the positive half-line with Lebesgue measure. "
                + "The synthesis T_N(c) has representative given by the sum of "
                + "c_k fract(1/(k x)) for k from 1 through N. The coefficient c_k "
                + "has Lean coordinate k-1. The harmonic number H_N is the sum of "
                + "1/k over the same indices. For N = 0 both sums are empty.")),
            Describe.Lean(
                DescribeId.Create("synthesis-weighted-gram-lower"),
                DeclarationHandle.Create(Prefix + "synthesis_weighted_gram_lower"),
                H("Lower bound for the synthesis energy"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In the reciprocal variable u, the representative on each cell "
                        + "(j,j+1) is affine with common slope A, the reciprocal tail moment, "
                        + "and intercept -B_j. Its "
                        + "unit-cell mean is M_j = A(j+1/2) - B_j. The divisor sum J_j "
                        + "equals B_j - B_(j-1), so J_j = A + M_(j-1) - M_j.")),
                    Paragraph(Text(
                        "The reciprocal change of variables gives energy density "
                        + "|T_N(c)(1/u)|^2/u^2. Jensen's inequality for the squared norm "
                        + "on each unit cell and "
                        + "the bounds u/j <= 1 on (j-1,j) and u/j <= 2 on (j,j+1) "
                        + "bound the norms of the two weighted mean vectors by one and "
                        + "two times the synthesis norm. On (0,1) the affine intercept "
                        + "vanishes, so that cell has energy |A|^2. Mathlib's "
                        + "sum_Ioo_inv_sq_le on the natural interval (0,N+1) bounds "
                        + "the sum of 1/j^2 by two, so the vector A/j has norm at most "
                        + "sqrt(2) times the synthesis norm. The triangle inequality bounds "
                        + "the norm of J_j/j by (3 + sqrt(2)) times the synthesis norm.")),
                    Paragraph(Text(
                        "Additive Mobius inversion expresses the weighted coefficient "
                        + "vector as a sum over d from 1 through N. The d-th summand "
                        + "inserts J_j/j at coordinate dj within the index range and "
                        + "multiplies it by mu(d)/d. Each insertion contracts the "
                        + "Euclidean norm. The triangle inequality contributes the "
                        + "nonnegative factor H_N, and squaring yields the stated constant. "
                        + "Since sqrt(2) < 2, this also gives the bound with coefficient 25."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanTailCentering"))
        ]));
}
