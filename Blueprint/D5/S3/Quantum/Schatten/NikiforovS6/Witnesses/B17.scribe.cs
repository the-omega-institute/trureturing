using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B17Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B17";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B17", H("Normalized sign-core batch B17"), Blocks(
            Describe.Lean(DescribeId.Create("b17-rowsb17-checked"),
                DeclarationHandle.Create(Module + ".rowsB17_checked"), H("rowsB17_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B17 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b17-rowsb17-mask"),
                DeclarationHandle.Create(Module + ".rowsB17_mask"), H("rowsB17_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B17 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
