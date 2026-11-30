using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class AllWitnessesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/AllWitnesses";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized core catalog", H("Normalized core catalog"), Blocks(
            Describe.Lean(DescribeId.Create("allwitnesses-catalog-checked"),
                DeclarationHandle.Create(Module + ".catalog_checked"), H("catalog_checked"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Each catalog row passes its singularity, inertia or separation check."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("allwitnesses-catalog-covers"),
                DeclarationHandle.Create(Module + ".catalog_covers"), H("catalog_covers"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every 15-bit normalized core belongs to the orbit of some catalog row under a permutation fixing index zero."))), DescribeRole.Theorem))));
}
