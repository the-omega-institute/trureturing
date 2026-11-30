using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class CatalogDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Catalog";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Validation of the normalized core cases", H("Validation of the normalized core cases"), Blocks(
            Describe.Lean(DescribeId.Create("catalog-core-evidence-sound"),
                DeclarationHandle.Create(Module + ".core_evidence_sound"), H("core_evidence_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A passing singularity or signature witness excludes its core, and a passing eligible witness provides the checked inverse and extension data consumed in the matrix argument."))), DescribeRole.Theorem))));
}
