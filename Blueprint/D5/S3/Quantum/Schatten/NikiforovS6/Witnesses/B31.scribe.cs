using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B31Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B31";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B31", H("Normalized sign-core batch B31"), Blocks(
            Describe.Lean(DescribeId.Create("b31-rowsb31-checked"),
                DeclarationHandle.Create(Module + ".rowsB31_checked"), H("rowsB31_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B31 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b31-rowsb31-mask"),
                DeclarationHandle.Create(Module + ".rowsB31_mask"), H("rowsB31_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B31 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
