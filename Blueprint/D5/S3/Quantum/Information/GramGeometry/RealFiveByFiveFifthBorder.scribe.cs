using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveFifthBorderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The residual and symmetric border of a singular slice in a five-by-five real norm composition.",
        H("Aligned singular slices and the fifth eigenvalue"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("aligned-fifth-residual"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthBorder.exists_fifth_eigenvalue_cell_deficits"),
                H("The aligned cells control the fifth covariance direction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The same aligned singular direction controls the cell residual and the " +
                    "symmetric-border term in the fifth eigenvalue estimate."))),
                DescribeRole.Theorem))));
}
