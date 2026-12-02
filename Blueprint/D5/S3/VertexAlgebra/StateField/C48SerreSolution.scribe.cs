using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48SerreSolutionDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48SerreSolution.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An analytic solution to the c = 48 fourth-order MLDE",
        H("The Analytic Central-Charge-48 Character"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-numerator-solves-mlde"),
                DeclarationHandle.Create(Source + "numerator_solves_mlde"),
                H("The numerator satisfies the weight-24 equation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The numerator E₄⁶ − 1488 E₄³Δ + 159769 Δ² is annihilated on the upper "
                        + "half-plane by the weight-24 shift of the fourth-order equation of Tuite "
                        + "and Van (arXiv:1401.5229v1, Section 6, ℓ = 3). The normalized coefficients "
                        + "on the fourth, second, first and zeroth Serre iterates are 27737, "
                        + "−3275071 E₄/36, 27049703 E₆/216 and −56448 E₄².")),
                    Paragraph(Text(
                        "The Ramanujan identities compute the successive Serre derivatives. "
                        + "The resulting polynomial has the factor E₄³ − E₆² − 1728 Δ, "
                        + "which vanishes identically."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-analytic-quotient-solves-mlde"),
                DeclarationHandle.Create(Source + "character_solves_mlde"),
                H("The quotient satisfies the weight-zero equation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The quotient of the numerator by Δ² satisfies the weight-zero equation "
                        + "on the upper half-plane. The weight-24 Serre derivative of Δ² vanishes. "
                        + "The product rule carries multiplication by Δ² through all four iterates, "
                        + "and Δ² is everywhere nonzero on the upper half-plane."))),
                DescribeRole.Theorem))));
}
