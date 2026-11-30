using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B03Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B03";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B03", H("Normalized sign-core batch B03"), Blocks(
            Describe.Lean(DescribeId.Create("b03-rowsb03-checked"),
                DeclarationHandle.Create(Module + ".rowsB03_checked"), H("rowsB03_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B03 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b03-rowsb03-mask"),
                DeclarationHandle.Create(Module + ".rowsB03_mask"), H("rowsB03_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B03 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
