using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B30Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B30";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B30", H("Normalized sign-core batch B30"), Blocks(
            Describe.Lean(DescribeId.Create("b30-rowsb30-checked"),
                DeclarationHandle.Create(Module + ".rowsB30_checked"), H("rowsB30_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B30 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b30-rowsb30-mask"),
                DeclarationHandle.Create(Module + ".rowsB30_mask"), H("rowsB30_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B30 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
