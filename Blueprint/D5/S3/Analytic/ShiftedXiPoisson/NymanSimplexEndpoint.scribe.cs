using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanSimplexEndpointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tetrahedral exponential average has a triangular endpoint coefficient.",
        H("The simplex endpoint coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-endpoint-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint.tetrahedronAverage_endpoint_limit"),
                H("The fourth exponent tends to negative infinity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix any real α, β and γ. Let A(α, β, γ, δ) be the uniform probability "
                        + "average of exp(αx₁ + βx₂ + γx₃ + δx₄) over nonnegative x₁, x₂, x₃, "
                        + "x₄ with sum one. Let T(η) be the uniform probability average of "
                        + "exp(αx₁ + βx₂ + ηx₃) over nonnegative x₁, x₂, x₃ with sum one. "
                        + "In the coordinates used by Lean these averages are six times the "
                        + "tetrahedral integral and twice the triangular integral, respectively. "
                        + "As real λ tends to positive infinity, λ A(α, β, γ, −λ)/3 tends to T(γ).")),
                    Paragraph(Text(
                        "The coordinate identity gives (γ − δ) A(α, β, γ, δ)/3 = T(γ) − T(δ) "
                        + "for every real α, β, γ and δ, including γ = δ. At fixed x₁ and x₂ in "
                        + "the triangle, put R = 1 − x₁ − x₂ and integrate over 0 ≤ x₃ ≤ R "
                        + "with x₄ = R − x₃. Multiplication by γ − δ makes the integrand a "
                        + "derivative in x₃. Its value at the upper endpoint gives the exponent "
                        + "γ on R and its value at the lower endpoint gives δ on R. The "
                        + "coordinate split preserves Lebesgue volume, so the two slice "
                        + "endpoints integrate to the stated difference of face averages.")),
                    Paragraph(Text(
                        "For δ = −λ the identity reduces the scaled average to "
                        + "λ/(λ + γ) times T(γ) − T(−λ), with the ratio multiplying the whole "
                        + "difference. The ratio tends to one. The term T(−λ) tends to zero "
                        + "by dominated convergence because R is positive off a null edge "
                        + "and the integrand is bounded by exp(|α| + |β|) for λ ≥ 0.")),
                    Paragraph(Text(
                        "The coordinate identity is the exponential case of the divided-difference "
                        + "recursion with the simplex integral in de Boor, Divided Differences, "
                        + "equation (52). Watson’s lemma gives an alternative endpoint method. "
                        + "https://dlmf.nist.gov/2.3.ii")),
                    Paragraph(Text(
                        "In the finite-scale Nyman grid theorem, a fourth rate rₖ in [0, 1] "
                        + "with k(1 − rₖ) tending to a fixed λ ≥ 0 yields the factor "
                        + "A(α, β, γ, −λ)/3 multiplying the prefactor in the grid limit. "
                        + "With the other grid hypotheses in force, applying the endpoint "
                        + "coefficient to that factor gives a successive limit in which "
                        + "the cutoff tends to infinity first."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound"))
        ]));
}
