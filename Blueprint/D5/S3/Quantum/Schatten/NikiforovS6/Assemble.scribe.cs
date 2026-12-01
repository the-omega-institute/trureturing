using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class AssembleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Assemble";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From checked cores to matrix nonexistence", H("From checked cores to matrix nonexistence"), Blocks(
            Describe.Lean(DescribeId.Create("assemble-refute-from-catalog"),
                DeclarationHandle.Create(Module + ".refute_from_catalog"), H("refute_from_catalog"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A checked catalog covering all normalized core codes excludes a real symmetric sign matrix with six equal nonzero singular values at every finite order."))), DescribeRole.Theorem))));
}
