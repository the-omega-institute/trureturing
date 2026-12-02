using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B20Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B20";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B20", H("Normalized sign-core batch B20"), Blocks(
            Describe.Lean(DescribeId.Create("b20-rowsb20-checked"),
                DeclarationHandle.Create(Module + ".rowsB20_checked"), H("rowsB20_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B20 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b20-rowsb20-mask"),
                DeclarationHandle.Create(Module + ".rowsB20_mask"), H("rowsB20_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B20 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
