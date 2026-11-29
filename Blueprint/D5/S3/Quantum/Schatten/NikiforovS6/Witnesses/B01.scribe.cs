using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B01Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B01";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B01", H("Normalized sign-core batch B01"), Blocks(
            Describe.Lean(DescribeId.Create("b01-rowsb01-checked"),
                DeclarationHandle.Create(Module + ".rowsB01_checked"), H("rowsB01_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B01 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b01-rowsb01-mask"),
                DeclarationHandle.Create(Module + ".rowsB01_mask"), H("rowsB01_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B01 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
