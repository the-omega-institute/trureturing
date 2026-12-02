using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B28Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B28";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B28", H("Normalized sign-core batch B28"), Blocks(
            Describe.Lean(DescribeId.Create("b28-rowsb28-checked"),
                DeclarationHandle.Create(Module + ".rowsB28_checked"), H("rowsB28_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B28 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b28-rowsb28-mask"),
                DeclarationHandle.Create(Module + ".rowsB28_mask"), H("rowsB28_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B28 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
