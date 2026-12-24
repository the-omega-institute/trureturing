using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class TwoClockWickCostDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two opposite shears of a canonical covariance have a sharp joint Wick cost.",
        H("The two-clock Wick covariance cost"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-clock-wick-cost"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/TwoClockWickCost.two_clock_cost"),
                H("The sharp cost of opposite shears"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two calibrated probes shear a common centered canonical covariance in opposite directions about their midpoint. Assume the two diagonal variances are nonnegative and the covariance determinant is at least one quarter the squared commutator magnitude.")),
                    Paragraph(Text("The sum of the two centered Wick costs has minimum four times the squared commutator magnitude times the square of the half-shear parameter. The cost gap splits into a diagonal balance square, the uncertainty determinant surplus and the squared cross covariance.")),
                    Paragraph(Text("Equality holds exactly when the cross covariance vanishes, the determinant bound is saturated, and the diagonal variance ratio is one plus the square of the half-shear. The positive diagonal pair with that determinant and ratio attains the bound."))),
                DescribeRole.Theorem)
        ), []));
}
