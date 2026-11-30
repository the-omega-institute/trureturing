using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B21Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B21";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B21", H("Normalized sign-core batch B21"), Blocks(
            Describe.Lean(DescribeId.Create("b21-rowsb21-checked"),
                DeclarationHandle.Create(Module + ".rowsB21_checked"), H("rowsB21_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B21 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b21-rowsb21-mask"),
                DeclarationHandle.Create(Module + ".rowsB21_mask"), H("rowsB21_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B21 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
