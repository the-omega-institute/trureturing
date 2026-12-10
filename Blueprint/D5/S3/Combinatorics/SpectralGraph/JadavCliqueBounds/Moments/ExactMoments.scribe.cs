using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class ExactMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExactMoments",
            "Exact cubic and quartic trace expectations.",
            "evidence-not-specified-by-formal-manifest"),
        H("The exact fourth Laplacian trace expectation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-center-lap-four"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExactMoments.integral_centerLap_four"),
                H("The exact fourth Laplacian trace expectation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The quartic sum uses the fourth moment of one standardized edge and six arrangements of each incident pair. The contribution from each unordered incident pair is eighteen for the Laplacian and four for adjacency."))),
                DescribeRole.Theorem))));
}
