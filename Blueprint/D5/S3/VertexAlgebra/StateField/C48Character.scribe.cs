using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CharacterDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48Character.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The central-charge-48 character and its grade dimensions",
        H("The Central-Charge-48 Character"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-character-formula-and-dimensions"),
                DeclarationHandle.Create(Source + "character_formula_and_dimensions"),
                H("Weight-24 form and dimensions in grades three through five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let d be a sequence of natural numbers beginning with 1, 0, 1. "
                        + "If Δ² times the Laurent series Z = Σ d(n) q^(n−2) is the "
                        + "period-one expansion of a level-one weight-24 form, that form is "
                        + "E₄⁶ − 1488 E₄³Δ + 159769 Δ². Witten gives the equivalent formula "
                        + "Z = J² − 393767, where J = E₄³/Δ − 744 (arXiv:0706.3359).")),
                    Paragraph(Text(
                        "The integer coefficient certificate gives agreement through degree "
                        + "two. The level-one Sturm bound forces equality of the forms. "
                        + "Comparing the next three coefficients gives dimensions 42,987,520, "
                        + "40,491,909,396 and 8,504,046,600,192."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-character-analytic-mlde"),
                DeclarationHandle.Create(Source + "analytic_character_solves_mlde"),
                H("The character determined by the expansion solves the analytic equation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a weight-24 form f with the expansion and initial dimensions above, "
                        + "and a function F on the upper half-plane with Δ²F = f pointwise. "
                        + "The character formula identifies f with the common numerator. "
                        + "Since Δ² never vanishes there, F is the analytic quotient and satisfies "
                        + "the weight-zero Tuite–Van equation."))),
                DescribeRole.Theorem))));
}
