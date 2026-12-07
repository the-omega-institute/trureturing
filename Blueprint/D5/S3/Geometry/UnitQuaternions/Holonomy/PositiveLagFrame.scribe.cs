using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class PositiveLagFrameDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026positivelags");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Frobenius gains and condition number of the native quarter-turn frame.",
        H("Frobenius gains of the native quarter turns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-lag-frame"),
                DeclarationHandle.Create(Module + "pooled_response_decomposition"),
                H("The four gains of the actual quarter-turn response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For pooled visibility g the gains are 1 on scalars, (1+g)/2 on trace-free diagonals, (2+g)/3 on skew matrices, and (1+2g)/3 on symmetric matrices with zero diagonal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-condition"),
                DeclarationHandle.Create(Module + "frobenius_condition_eq"),
                H("The condition number of the matrix response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For visibility between -1/2 and 1, the largest Frobenius gain is one and the smallest is (1+2g)/3. The condition number is infinite at g=-1/2."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)")))));
}
