using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanSimplexEndpointRateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform upper bound on the difference between the scaled tetrahedral average and its triangular endpoint.",
        H("Rate of approach to the simplex endpoint"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-endpoint-rate"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate.tetrahedronAverage_endpoint_rate"),
                H("Inverse-linear endpoint error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix real face exponents α, β and γ. Write T₃(η) for the triangle "
                        + "probability average of exp(αx₁ + βx₂ + ηx₃). Write T₄(δ) for the tetrahedral "
                        + "probability average of exp(αx₁ + βx₂ + γx₃ + δx₄). The nonnegative "
                        + "coordinates sum to one in both averages. The probability normalization "
                        + "is twice the coordinate integral on the triangle and six times the "
                        + "coordinate integral on the tetrahedron.")),
                    Paragraph(Text(
                        "One constant C ≥ 0 bounds |λ T₄(−λ)/3 − T₃(γ)| by C/(1 + λ) "
                        + "for every real λ ≥ 0. The proof gives the choice "
                        + "C = 4 exp(|α| + |β|) + 2 |γ| exp(|α| + |β| + |γ|).")),
                    Paragraph(Text(
                        "The multiplicative simplex identity writes the signed discrepancy as "
                        + "−T₃(−λ) − γ T₄(−λ)/3, including λ + γ = 0. "
                        + "Slicing either integral in its slack coordinate reduces the bound "
                        + "to an exponential integral over an interval of length at most one. "
                        + "Its integral is at most 2/(1 + λ). The other exponents are bounded "
                        + "on the corresponding simplices by their absolute-value sums."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound"))
        ]));
}
