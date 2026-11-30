using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B07Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B07";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B07", H("Normalized sign-core batch B07"), Blocks(
            Describe.Lean(DescribeId.Create("b07-rowsb07-checked"),
                DeclarationHandle.Create(Module + ".rowsB07_checked"), H("rowsB07_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B07 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b07-rowsb07-mask"),
                DeclarationHandle.Create(Module + ".rowsB07_mask"), H("rowsB07_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B07 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
