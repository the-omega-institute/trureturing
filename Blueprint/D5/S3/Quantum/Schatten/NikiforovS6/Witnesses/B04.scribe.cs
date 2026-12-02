using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B04Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B04";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B04", H("Normalized sign-core batch B04"), Blocks(
            Describe.Lean(DescribeId.Create("b04-rowsb04-checked"),
                DeclarationHandle.Create(Module + ".rowsB04_checked"), H("rowsB04_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B04 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b04-rowsb04-mask"),
                DeclarationHandle.Create(Module + ".rowsB04_mask"), H("rowsB04_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B04 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
