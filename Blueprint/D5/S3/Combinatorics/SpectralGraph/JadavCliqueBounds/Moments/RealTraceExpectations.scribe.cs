using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class RealTraceExpectationsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/RealTraceExpectations",
            "Limits of real adjacency and Laplacian trace expectations in orders one through four.",
            "evidence-not-specified-by-formal-manifest"),
        H("Expectation limits for the real spectral traces"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-trace-adj-expectation-limit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/RealTraceExpectations.real_trace_adj_expectation_limit"),
                H("Expectation limits for the real spectral traces"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each fixed interior p and each order from one to four, the pointwise trace identities transport the exact adjacency and Laplacian expectation limits to the real normalized matrices under the actual graph law."))),
                DescribeRole.Theorem))));
}
