using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B19Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B19";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B19", H("Normalized sign-core batch B19"), Blocks(
            Describe.Lean(DescribeId.Create("b19-rowsb19-checked"),
                DeclarationHandle.Create(Module + ".rowsB19_checked"), H("rowsB19_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B19 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b19-rowsb19-mask"),
                DeclarationHandle.Create(Module + ".rowsB19_mask"), H("rowsB19_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B19 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
