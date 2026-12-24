using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class ComparisonEstimatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEstimates",
            "Quantitative energy and eigenvalue estimates from normalized moments.",
            "evidence-not-specified-by-formal-manifest"),
        H("Quantitative transfer to the graph Laplacian energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lap-energy-error"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEstimates.lap_energy_error"),
                H("Quantitative transfer to the graph Laplacian energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Control the shift by the observed average degree and the contribution of the constant Laplacian mode to compare the uncentered graph energy with its centered normalized spectrum."))),
                DescribeRole.Theorem))));
}
