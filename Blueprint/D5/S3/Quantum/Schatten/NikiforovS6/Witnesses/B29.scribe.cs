using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B29Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B29";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B29", H("Normalized sign-core batch B29"), Blocks(
            Describe.Lean(DescribeId.Create("b29-rowsb29-checked"),
                DeclarationHandle.Create(Module + ".rowsB29_checked"), H("rowsB29_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B29 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b29-rowsb29-mask"),
                DeclarationHandle.Create(Module + ".rowsB29_mask"), H("rowsB29_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B29 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
