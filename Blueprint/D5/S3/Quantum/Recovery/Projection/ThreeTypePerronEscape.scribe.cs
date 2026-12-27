using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class ThreeTypePerronEscapeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three-type Perron escape", H("Literal mixed-rank three-branch incidence with exact own-route obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("three-type-normalized-gate"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape.three_type_normalized_gate"),
                H("Uniform normalized square-root gate for the rational one-cross perturbation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three-coordinate product-vector residual is nonnegative for every pair of nonnegative unit vectors. The unperturbed Perron residual is decomposed into the unit overlap gap and the exact weighted squared deviations from the positive tight row. Coordinate and bilinear bounds control the perturbation by the square root of the residual; completing the square verifies the full gate, including all boundary probabilities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-three-type-escape"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape.actual_three_type_escape"),
                H("Actual full probability-pair gate and exact three source budgets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The shared actual branching is (1,2,3) at reference dimension two, with two private unit rows each for the first two sources. The effective matrix has one strictly positive cross, from the third source to the second destination, and physical own factors 1,4,6 and cross factor 4. The protected quartic probability equivalence imports the full arbitrary probability-pair gate rather than pair reductions. All shared and private source payments sum exactly to one at loss 11/12 minus one ten-millionth."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-three-type-own-lower"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape.actual_three_type_own_lower"),
                H("Every feasible own-only route requires loss at least 11/12"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary effective own coefficients with the literal source budget inequalities, the full shared row gate evaluated at the positive probability (1/10,2/5,1/2) gives a weighted affine inequality. Combining it with all three source budget bounds forces loss at least 11/12."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-three-type-own-attainment"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape.actual_three_type_own_attainment"),
                H("Exact own-only loss attained over the whole row gate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At loss 11/12, the effective diagonal coefficients 5/6,5/24,1/6 satisfy all probability-pair tests by an exact sum of squares and all three source budgets. Together with the lower bound and the rational cross-route witness this proves strict improvement over the exact own-only optimum in this literal scalar incidence. The more general quantitative spanning-tree escape and arbitrary joint CPTP interpretation are separate written mathematics, not claimed as part of this native tranche."))), DescribeRole.Theorem))));
}
