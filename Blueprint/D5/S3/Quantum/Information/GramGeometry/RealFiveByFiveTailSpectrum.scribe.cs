using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveTailSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilinear product zeros force covariance energy past the sixth and seventh eigenvalues.",
        H("Covariance energy beyond the leading modes"),
        Blocks(Describe.Lean(
            DescribeId.Create("sixth-and-seventh-prefix-bounds"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds"),
            H("Bounds for six and seven leading eigenvalues"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the outputs of a finite real five-by-five norm composition have dimension " +
                    "at least seven. Its raw output covariance has trace 25. The sum of its six " +
                    "largest eigenvalues is at most 22, and the sum of its seven largest eigenvalues " +
                    "is at most 23.")),
                Paragraph(Text(
                    "Project the composition to the leading output eigenspaces. The real bilinear " +
                    "zero theorems in dimensions (3, 5, 6) and (4, 5, 7) yield three and two " +
                    "unit product inputs, respectively, that are killed by these projections. " +
                    "Their first factors can be chosen orthonormally by successive restriction to " +
                    "orthogonal complements. Bessel's inequality puts one unit of trace in the " +
                    "covariance tail for each of these product inputs."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("real-flat-five-by-five-improved-six-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_six_improved"),
            H("An improved bound for the sixth eigenvalue prefix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let a real positive semidefinite Gram on two five-dimensional factors " +
                    "give identity quadratic values on every real product. The sum of the six " +
                    "largest raw eigenvalues is at most 12 plus four times the square root " +
                    "of six, strictly below 22.")),
                Paragraph(Text(
                    "Three orthonormal product inputs have no leading-six component. " +
                    "A signed combination of dual vectors finds a three-dimensional local " +
                    "subspace where the bilinear zero theorem supplies a fourth product input. " +
                    "Its squared projection onto the first three is at most one third. " +
                    "Bounding the tail on the orthogonal residual yields the sharper estimate."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("real-flat-five-by-five-conditional-seven-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_seven_conditional"),
            H("A gap in the seventh eigenvalue prefix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let a real positive semidefinite Gram on two five-dimensional factors " +
                    "give identity quadratic values on every real product. If its six largest " +
                    "raw eigenvalues sum to at least 65/3, its seven largest sum to strictly " +
                    "less than 574/25.")),
                Paragraph(Text(
                    "Two orthonormal product inputs have no leading-seven component. " +
                    "A third product input comes from a left or right hyperplane chosen " +
                    "according to the overlap of the first two right factors. Its energy in " +
                    "their span is at most three quarters. A tail trace gap follows by " +
                    "bounding the energy of the orthogonal component."))),
            DescribeRole.Theorem))));
}
