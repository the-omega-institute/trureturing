using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class DirichletLengthMeanSquareDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A length-weighted Dirichlet mean-square bound",
        H("A Fejer majorant for the mean square"),
        Blocks(Describe.Lean(
            DescribeId.Create("length-weighted-mean-square"),
            DeclarationHandle.Create("D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare.length_weighted_mean_square"),
            H("Length-weighted coefficient energy"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Take a natural cutoff N, complex coefficients a(n) and a real height T ≥ 2. "
                    + "For P(t) = Σ a(n) exp(−it log n), with 1 ≤ n ≤ N, the integral of |P(t)|² "
                    + "from zero to T is bounded by 32π times the sum of (T + n)|a(n)|² on the same cutoff.")),
                Paragraph(Text("With b = 1/T, the Fejer kernel is at least b/(8π) on the integration window. "
                    + "Its triangular Fourier transform eliminates pairs whose logarithmic frequencies differ "
                    + "by more than b. For a fixed n, any contributing positive integer m satisfies "
                    + "|m − n| ≤ 2bn, so the row has at most 1 + 4bn entries. Pair symmetry and the "
                    + "inequality 2|a(m)a(n)| ≤ |a(m)|² + |a(n)|² give the stated coefficient weight.")),
                Paragraph(Text("Applying the bound to the full weighted von Mangoldt series requires passage "
                    + "from finite cutoffs and a separate estimate of its weighted coefficients."),
                    Ref("D5/S3/Analytic/Asymptotics/DirichletPolynomialMeanSquare"),
                    Ref("D5/S3/Analytic/Fourier/AngularFejerKernel"))),
            DescribeRole.Theorem))));
}
