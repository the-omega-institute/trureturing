using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class DayFormulaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Day's rational-symbol determinant formula.",
        H("Day's rational-symbol determinant formula"),
        Blocks(Describe.Lean(
            DescribeId.Create("det-balanced-split-poles"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula.det_balanced_split_poles"),
            H("Day's rational-symbol determinant formula"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("In the balanced case the two pole polynomials have equal degree. The determinant is a sum over selections of numerator roots with product bases. The denominator contains the cross differences of selected and unselected roots and the factor from the pole resultant. The coefficient-space proof permits repeated poles."))),
            DescribeRole.Theorem))));
}
