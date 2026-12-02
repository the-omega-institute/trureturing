using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B16Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B16";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B16", H("Normalized sign-core batch B16"), Blocks(
            Describe.Lean(DescribeId.Create("b16-rowsb16-checked"),
                DeclarationHandle.Create(Module + ".rowsB16_checked"), H("rowsB16_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B16 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b16-rowsb16-mask"),
                DeclarationHandle.Create(Module + ".rowsB16_mask"), H("rowsB16_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B16 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
