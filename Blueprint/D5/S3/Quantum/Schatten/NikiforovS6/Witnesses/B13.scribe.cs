using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B13Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B13";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B13", H("Normalized sign-core batch B13"), Blocks(
            Describe.Lean(DescribeId.Create("b13-rowsb13-checked"),
                DeclarationHandle.Create(Module + ".rowsB13_checked"), H("rowsB13_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B13 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b13-rowsb13-mask"),
                DeclarationHandle.Create(Module + ".rowsB13_mask"), H("rowsB13_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B13 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
