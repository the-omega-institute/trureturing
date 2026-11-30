using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B14Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B14";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B14", H("Normalized sign-core batch B14"), Blocks(
            Describe.Lean(DescribeId.Create("b14-rowsb14-checked"),
                DeclarationHandle.Create(Module + ".rowsB14_checked"), H("rowsB14_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B14 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b14-rowsb14-mask"),
                DeclarationHandle.Create(Module + ".rowsB14_mask"), H("rowsB14_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B14 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
