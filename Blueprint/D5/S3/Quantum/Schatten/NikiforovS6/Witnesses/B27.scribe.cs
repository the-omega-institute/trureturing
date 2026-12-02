using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6.Witnesses;

internal sealed class B27Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B27";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized sign-core batch B27", H("Normalized sign-core batch B27"), Blocks(
            Describe.Lean(DescribeId.Create("b27-rowsb27-checked"),
                DeclarationHandle.Create(Module + ".rowsB27_checked"), H("rowsB27_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every core certificate in batch B27 passes the integer checker."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("b27-rowsb27-mask"),
                DeclarationHandle.Create(Module + ".rowsB27_mask"), H("rowsB27_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The batch B27 mask records the permutation orbits of its representative codes."))), DescribeRole.Theorem))));
}
