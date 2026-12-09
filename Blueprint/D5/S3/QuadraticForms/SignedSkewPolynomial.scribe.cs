using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class SignedSkewPolynomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A continuous odd real skew family of order two modulo four has a continuous odd function whose zeros imply singularity.",
        H("Signed singularity test for odd skew families"),
        Blocks(Describe.Lean(
            DescribeId.Create("continuous-odd-singularity-test"),
            DeclarationHandle.Create(
                "D5/S3/QuadraticForms/SignedSkewPolynomial.exists_continuous_odd_of_skewFamily"),
            H("A continuous odd function detects singular parameters"),
            Statement(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let X be a topological space equipped with negation. Let m be odd and " +
                    "let A map X to real matrices of order 2m. Assume that every entry is " +
                    "continuous, every matrix is skew-symmetric and A(-x) = -A(x). " +
                    "There is a continuous odd function f from X to the reals such that " +
                    "at every x with f(x) = 0 the matrix A(x) is singular.")),
                Paragraph(Text(
                    "Alternate the product of m adjacent bilinear pairings. Each term has " +
                    "odd degree in the matrix entries. On a symplectic basis the terms with " +
                    "nonzero product all have the same positive signed value, including the " +
                    "identity listing. The alternating evaluation is therefore nonzero for " +
                    "an invertible skew matrix."))),
            DescribeRole.Theorem))));

    private static StatementSource Statement()
    {
        var x = F.Id("x");
        var a = F.Id("A");
        var fx = Call("f", x);
        var ax = Call("A", x);
        return StatementSource.FromAuthor(Disp(Seq(
            Call("Odd", F.Id("m")), Sp, Land, Sp, Call("EntrywiseContinuous", a), Sp, Land, Sp,
            Open, Forall, Sp, x, Comma, Sp, Call("Skew", ax), Sp, Land, Sp,
            Seq(a, Open, Minus, x, Close), Sp, Eq, Sp, Minus, ax, Close,
            Sp, Longrightarrow, Sp,
            Exists, Sp, F.Id("f"), Colon, Sp, F.Id("X"), Sp, Rightarrow, Sp,
            Mathbb, Grp(F.Id("R")), Comma, Sp, Call("Continuous", F.Id("f")), Sp, Land, Sp,
            Open, Forall, Sp, x, Comma, Sp, Seq(F.Id("f"), Open, Minus, x, Close),
            Sp, Eq, Sp, Minus, fx, Close, Sp, Land, Sp,
            Open, Forall, Sp, x, Comma, Sp, fx, Sp, Eq, Sp, F.D(0), Sp, Rightarrow, Sp,
            Call("det", ax), Sp, Eq, Sp, F.D(0), Close)));
    }
}
