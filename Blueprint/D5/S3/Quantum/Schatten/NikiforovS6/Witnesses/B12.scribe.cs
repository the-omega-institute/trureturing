using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B12Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B12";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B12", H("Normalized sign-core batch B12"), Blocks(
            Describe.Lean(DescribeId.Create("b12-rowsb12-checked"),
                DeclarationHandle.Create(Module + ".rowsB12_checked"), H("rowsB12_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B12 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b12-rowsb12-mask"),
                DeclarationHandle.Create(Module + ".rowsB12_mask"), H("rowsB12_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B12 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
