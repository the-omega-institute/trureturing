using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class LegendreThreeSquaresDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Legendre obstruction characterizes the natural numbers represented by three rational squares.",
        H("Three rational squares"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-three-square-criterion"),
            DeclarationHandle.Create("D5/S3/QuadraticForms/LegendreThreeSquares.rational_ternary_iff"),
            H("Rational representation and the Legendre obstruction"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/TernaryQuadraticForms/traversogianini2026threesquares")),
            Blocks(
                Paragraph(Text("A natural number n is a sum x² + y² + z² with x, y, z rational exactly when no natural numbers a and b satisfy n = 4ᵃ(8b + 7). This includes zero, represented by three zeros. For example 6 = 1² + 1² + 2², while 7 belongs to the excluded class.")),
                Paragraph(Text("The integral three-square theorem supplies witnesses for every admissible n. In the other direction, suppose n is excluded and choose a positive common denominator d of three rational witnesses. Clearing denominators represents nd² by three integer squares. Each factor of two in d adds one factor of four to nd², and the odd part of d has square congruent to one modulo eight. Thus nd² is still excluded by the integral theorem.")),
                Paragraph(Text("For a rational disk point (u/D, v/D) with positive integer D and nonnegative deficit n = D² − u² − v², multiplication by D converts each missing rational coordinate into a summand in a representation of n. The criterion therefore decides whether three rational coordinates complete the point to a unit vector."))),
            DescribeRole.Theorem))));
}
