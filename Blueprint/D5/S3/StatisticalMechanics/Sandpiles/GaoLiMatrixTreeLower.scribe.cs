using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiMatrixTreeLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiMatrixTreeLower";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The matrix-tree determinant bounds the number of earlier-parent assignments.", H("Matrix-tree lower bound from earlier parents"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaolimatrixtreelower-det-ge-earlier-assignments"),
                DeclarationHandle.Create(Module + ".det_ge_earlierAssignments"),
                H("det ge earlierAssignments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The matrix-tree determinant bounds the number of earlier-parent assignments."))),
                DescribeRole.Theorem))));
}
