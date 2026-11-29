using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class CatalogCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/CatalogCounts";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact counts of the core catalog", H("Exact counts of the core catalog"), Blocks(
            Describe.Lean(DescribeId.Create("catalogcounts-catalog-counts"),
                DeclarationHandle.Create(Module + ".catalog_counts"), H("catalog_counts"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The catalog has 544 representative rows, including 169 eligible cores. Its maximal extensions split into 10 deficient sign classes and 2,817 separated cases."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("catalogcounts-catalog-core-codes-distinct"),
                DeclarationHandle.Create(Module + ".catalog_core_codes_distinct"), H("catalog_core_codes_distinct"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The list of representative core codes contains no repetitions."))), DescribeRole.Theorem))));
}
