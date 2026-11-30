using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B26Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B26";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B26", H("Normalized sign-core batch B26"), Blocks(
            Describe.Lean(DescribeId.Create("b26-rowsb26-checked"),
                DeclarationHandle.Create(Module + ".rowsB26_checked"), H("rowsB26_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B26 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b26-rowsb26-mask"),
                DeclarationHandle.Create(Module + ".rowsB26_mask"), H("rowsB26_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B26 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
