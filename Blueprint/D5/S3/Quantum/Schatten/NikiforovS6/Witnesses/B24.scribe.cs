using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B24Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B24";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B24", H("Normalized sign-core batch B24"), Blocks(
            Describe.Lean(DescribeId.Create("b24-rowsb24-checked"),
                DeclarationHandle.Create(Module + ".rowsB24_checked"), H("rowsB24_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B24 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b24-rowsb24-mask"),
                DeclarationHandle.Create(Module + ".rowsB24_mask"), H("rowsB24_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B24 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
