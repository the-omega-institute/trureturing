using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class WordCovarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordCovariance",
            "Trace covariance sums and cancellation for disjoint and singleton edges.",
            "evidence-not-specified-by-formal-manifest"),
        H("Exact variance as a sum over pairs of edge words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("variance-norm-trace-word"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordCovariance.variance_normTrace_word"),
                H("Exact variance as a sum over pairs of edge words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The covariance expands as a trace product times the difference between the joint and factored edge moments. Disjoint supports and edges used just once across the pair have zero weight."))),
                DescribeRole.Theorem))));
}
