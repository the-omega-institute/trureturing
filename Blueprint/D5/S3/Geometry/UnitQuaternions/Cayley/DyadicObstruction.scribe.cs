using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Cayley;

internal sealed class DyadicCayleyObstructionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integral three-square shells and a signed Cayley obstruction for exact dyadic input.",
        H("Dyadic Cayley Obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("dyadic-three-square-integrality"),
                DeclarationHandle.Create(Owner + "integral_of_sum_three_sq_eq_int"), H("Integral three-square shells"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the sum of three dyadic squares is an integer, each of the three coordinates is an integer. Clear a common power-of-two denominator and descend using the divisibility of the three numerators when their square sum is a multiple of four."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-cayley-quarter-turn"),
                DeclarationHandle.Create(Owner + "dyadic_chart_quarter_turn_iff"), H("Exact signed quarter-turn threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There exist two pure dyadic inputs, both with squared norm at most the rational radius bound, whose Cayley lifts differ by right multiplication by the negative third Hamilton basis unit, exactly when the bound is at least one.")),
                    Paragraph(Text("Below one, the scalar and third imaginary coordinates of the lifts force the ratio of their denominators and its inverse to be dyadic, both between one half and two. The ratio must be one. The resulting translated dyadic triple has square sum two and third coordinate greater than one, in contradiction with integrality. The negative third basis unit and zero attain the threshold."))),
                DescribeRole.Theorem))));
}
