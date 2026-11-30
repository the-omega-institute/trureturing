using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B05Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B05";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B05", H("Normalized sign-core batch B05"), Blocks(
            Describe.Lean(DescribeId.Create("b05-rowsb05-checked"),
                DeclarationHandle.Create(Module + ".rowsB05_checked"), H("rowsB05_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B05 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b05-rowsb05-mask"),
                DeclarationHandle.Create(Module + ".rowsB05_mask"), H("rowsB05_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B05 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
