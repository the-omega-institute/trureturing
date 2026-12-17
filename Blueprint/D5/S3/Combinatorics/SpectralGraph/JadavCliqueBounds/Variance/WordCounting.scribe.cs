using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance;

internal sealed class WordCountingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordCounting",
            "Counting contributing pairs of words by their vertex labels.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Fintype.Pi")),
        H("Counting the surviving covariance terms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("count-surviving-pairs"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordCounting.count_surviving_pairs"),
                H("Counting the surviving covariance terms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive n, at most k edges and k plus one vertices occur in a contributing pair of words of positive length k. Encoding their endpoint slots by a pattern and by vertex labels gives a bound by a constant depending on k times n to the power k plus one."))),
                DescribeRole.Theorem))));
}
