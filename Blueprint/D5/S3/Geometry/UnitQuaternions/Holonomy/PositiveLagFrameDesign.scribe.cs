using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class PositiveLagFrameDesignDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026positivelags");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal delay distributions for the pooled frame observation.",
        H("Optimal delay distributions for the pooled frame observation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-lag-square"),
                DeclarationHandle.Create(Module + "triangle_positive_square"),
                H("The triangular cosine law is a nonnegative square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For positive n, adding 1/n to the triangular average gives the squared modulus of the sum of the first n+1 phasors, divided by n(n+1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-minimax"),
                DeclarationHandle.Create(Module + "triangular_minimax_weights"),
                H("Uniqueness of the minimax distribution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For n at least three and nonnegative weights of sum one, the uniform bound 3n/(n-2) over symmetric probability clocks and base delays holds exactly for the triangular distribution. Two-point clocks realize every phase, and double roots at the nonidentity roots of unity fix every coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-attainment"),
                DeclarationHandle.Create(Module + "minimax_attaining_clock"),
                H("A finite symmetric clock attains the lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For n at least three, averaging the nonidentity roots of unity gives all of the first n cosine moments equal to -1/n. The resulting clock gives condition 3n/(n-2) at unit delay for every normalized distribution over those lags."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-degeneracy"),
                DeclarationHandle.Create(Module + "one_or_two_singular"),
                H("One or two sampled lags can be singular"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For one or two permitted positive lags every normalized distribution has a symmetric probability clock making the pooled response singular."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)")))));
}
