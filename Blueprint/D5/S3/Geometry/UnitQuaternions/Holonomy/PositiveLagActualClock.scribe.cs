using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class PositiveLagActualClockDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagActualClock.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026positivelags");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive-lag conditioning of the actual width-one zero clock.",
        H("The actual width-one clock bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-lag-actual-clock"),
                DeclarationHandle.Create(Module + "actual_width_one_three_lag_bound"),
                H("The width-one zero clock has condition strictly below nine"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("At every nonzero base delay, the actual normalized width-one clock with weights 3:2:1 satisfies a strict bound. The proof applies the frozen strict visibility at four times the base delay to the equality case of the triangular square."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)")))));
}
