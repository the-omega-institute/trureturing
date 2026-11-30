using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B06Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B06";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B06", H("Normalized sign-core batch B06"), Blocks(
            Describe.Lean(DescribeId.Create("b06-rowsb06-checked"),
                DeclarationHandle.Create(Module + ".rowsB06_checked"), H("rowsB06_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B06 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b06-rowsb06-mask"),
                DeclarationHandle.Create(Module + ".rowsB06_mask"), H("rowsB06_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B06 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
