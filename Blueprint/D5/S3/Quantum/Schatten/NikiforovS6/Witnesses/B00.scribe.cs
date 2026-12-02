using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B00Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B00";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B00", H("Normalized sign-core batch B00"), Blocks(
            Describe.Lean(DescribeId.Create("b00-rowsb00-checked"),
                DeclarationHandle.Create(Module + ".rowsB00_checked"), H("rowsB00_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B00 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b00-rowsb00-mask"),
                DeclarationHandle.Create(Module + ".rowsB00_mask"), H("rowsB00_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B00 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
