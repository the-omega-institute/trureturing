using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B32Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B32";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B32", H("Normalized sign-core batch B32"), Blocks(
            Describe.Lean(DescribeId.Create("b32-rowsb32-checked"),
                DeclarationHandle.Create(Module + ".rowsB32_checked"), H("rowsB32_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B32 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b32-rowsb32-mask"),
                DeclarationHandle.Create(Module + ".rowsB32_mask"), H("rowsB32_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B32 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
