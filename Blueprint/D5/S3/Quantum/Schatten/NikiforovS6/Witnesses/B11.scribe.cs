using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B11Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B11";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B11", H("Normalized sign-core batch B11"), Blocks(
            Describe.Lean(DescribeId.Create("b11-rowsb11-checked"),
                DeclarationHandle.Create(Module + ".rowsB11_checked"), H("rowsB11_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B11 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b11-rowsb11-mask"),
                DeclarationHandle.Create(Module + ".rowsB11_mask"), H("rowsB11_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B11 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
