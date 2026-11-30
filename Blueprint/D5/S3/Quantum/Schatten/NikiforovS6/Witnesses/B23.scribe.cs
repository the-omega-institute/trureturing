using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B23Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B23";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B23", H("Normalized sign-core batch B23"), Blocks(
            Describe.Lean(DescribeId.Create("b23-rowsb23-checked"),
                DeclarationHandle.Create(Module + ".rowsB23_checked"), H("rowsB23_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B23 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b23-rowsb23-mask"),
                DeclarationHandle.Create(Module + ".rowsB23_mask"), H("rowsB23_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B23 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
