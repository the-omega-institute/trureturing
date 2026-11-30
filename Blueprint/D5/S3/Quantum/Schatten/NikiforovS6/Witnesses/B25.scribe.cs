using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B25Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B25";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B25", H("Normalized sign-core batch B25"), Blocks(
            Describe.Lean(DescribeId.Create("b25-rowsb25-checked"),
                DeclarationHandle.Create(Module + ".rowsB25_checked"), H("rowsB25_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B25 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b25-rowsb25-mask"),
                DeclarationHandle.Create(Module + ".rowsB25_mask"), H("rowsB25_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B25 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
