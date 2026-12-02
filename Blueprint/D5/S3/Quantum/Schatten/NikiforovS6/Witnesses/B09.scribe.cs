using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B09Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B09";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B09", H("Normalized sign-core batch B09"), Blocks(
            Describe.Lean(DescribeId.Create("b09-rowsb09-checked"),
                DeclarationHandle.Create(Module + ".rowsB09_checked"), H("rowsB09_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B09 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b09-rowsb09-mask"),
                DeclarationHandle.Create(Module + ".rowsB09_mask"), H("rowsB09_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B09 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
