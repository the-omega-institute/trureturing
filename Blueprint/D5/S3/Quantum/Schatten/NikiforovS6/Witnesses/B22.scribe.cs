using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B22Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B22";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B22", H("Normalized sign-core batch B22"), Blocks(
            Describe.Lean(DescribeId.Create("b22-rowsb22-checked"),
                DeclarationHandle.Create(Module + ".rowsB22_checked"), H("rowsB22_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B22 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b22-rowsb22-mask"),
                DeclarationHandle.Create(Module + ".rowsB22_mask"), H("rowsB22_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B22 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
