using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class WordPatternsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordPatterns",
            "Classification of singleton-free cubic and quartic words.",
            "evidence-not-specified-by-formal-manifest"),
        H("Patterns in a singleton-free word of length four"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no-singleton-four"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordPatterns.noSingleton_four"),
                H("Patterns in a singleton-free word of length four"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A word of length four with no singleton is constant or has two distinct symbols occurring twice. The position patterns support grouping the quartic terms without losing their multiplicities."))),
                DescribeRole.Theorem))));
}
