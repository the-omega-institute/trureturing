using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B08Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B08";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B08", H("Normalized sign-core batch B08"), Blocks(
            Describe.Lean(DescribeId.Create("b08-rowsb08-checked"),
                DeclarationHandle.Create(Module + ".rowsB08_checked"), H("rowsB08_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B08 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b08-rowsb08-mask"),
                DeclarationHandle.Create(Module + ".rowsB08_mask"), H("rowsB08_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B08 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
