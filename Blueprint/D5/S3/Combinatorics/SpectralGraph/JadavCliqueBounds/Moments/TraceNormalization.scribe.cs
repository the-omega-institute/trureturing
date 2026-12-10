using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class TraceNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/TraceNormalization",
            "Equality of the edge-sum and spectral trace normalizations.",
            "evidence-not-specified-by-formal-manifest"),
        H("The edge expansion and the spectral trace use the same normalization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("norm-trace-center-adj-eq-real-trace"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/TraceNormalization.normTrace_centerAdj_eq_real_trace"),
                H("The edge expansion and the spectral trace use the same normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For adjacency and the Laplacian, the two normalizations yield equal trace values for every n, every p in the unit interval, and every natural power order. The equality uses Lean's total operations at n equal to zero."))),
                DescribeRole.Theorem))));
}
