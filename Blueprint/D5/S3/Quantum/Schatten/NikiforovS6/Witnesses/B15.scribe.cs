using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B15Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B15";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B15", H("Normalized sign-core batch B15"), Blocks(
            Describe.Lean(DescribeId.Create("b15-rowsb15-checked"),
                DeclarationHandle.Create(Module + ".rowsB15_checked"), H("rowsB15_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B15 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b15-rowsb15-mask"),
                DeclarationHandle.Create(Module + ".rowsB15_mask"), H("rowsB15_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B15 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
