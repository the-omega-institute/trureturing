using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class DayLaurentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Day expansion at the damping limit.",
        H("Day expansion at the damping limit"),
        Blocks(Describe.Lean(
            DescribeId.Create("dampeddet-day-sum"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent.dampedDet_day_sum"),
            H("Day expansion at the damping limit"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("Taking the damping parameter to be one minus the power-series variable converts the damped Toeplitz determinant into a Laurent-series sum. Its bases have a nonzero constant factor and a unit normalized factor. Splitting indices into the two root clusters determines the pole order and the leading weight."))),
            DescribeRole.Theorem))));
}
