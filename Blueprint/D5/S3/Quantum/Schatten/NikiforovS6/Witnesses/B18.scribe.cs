using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B18Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B18";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B18", H("Normalized sign-core batch B18"), Blocks(
            Describe.Lean(DescribeId.Create("b18-rowsb18-checked"),
                DeclarationHandle.Create(Module + ".rowsB18_checked"), H("rowsB18_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B18 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b18-rowsb18-mask"),
                DeclarationHandle.Create(Module + ".rowsB18_mask"), H("rowsB18_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B18 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
