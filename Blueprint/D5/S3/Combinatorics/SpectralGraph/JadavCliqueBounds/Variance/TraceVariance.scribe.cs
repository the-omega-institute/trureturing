using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance;

internal sealed class TraceVarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceVariance",
            "Inverse-order variance bounds for normalized graph matrix traces.",
            "evidence-not-specified-by-formal-manifest"),
        H("Inverse-order trace variance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("variance-adj-le"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceVariance.variance_adj_le"),
                H("Inverse-order trace variance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed p and every positive power order k, the adjacency and Laplacian normalized trace variances are bounded by traceVarianceBound p k divided by n. A zero-size graph is handled by the total normalization."))),
                DescribeRole.Theorem))));
}
