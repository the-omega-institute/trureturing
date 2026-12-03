using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B10Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B10";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B10", H("Normalized sign-core batch B10"), Blocks(
            Describe.Lean(DescribeId.Create("b10-rowsb10-checked"),
                DeclarationHandle.Create(Module + ".rowsB10_checked"), H("rowsB10_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B10 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b10-rowsb10-mask"),
                DeclarationHandle.Create(Module + ".rowsB10_mask"), H("rowsB10_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B10 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
