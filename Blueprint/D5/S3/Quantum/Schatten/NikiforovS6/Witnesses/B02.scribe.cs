using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B02Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B02";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B02", H("Normalized sign-core batch B02"), Blocks(
            Describe.Lean(DescribeId.Create("b02-rowsb02-checked"),
                DeclarationHandle.Create(Module + ".rowsB02_checked"), H("rowsB02_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B02 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b02-rowsb02-mask"),
                DeclarationHandle.Create(Module + ".rowsB02_mask"), H("rowsB02_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B02 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
