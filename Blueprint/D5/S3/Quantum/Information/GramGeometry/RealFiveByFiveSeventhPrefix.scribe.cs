using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveSeventhPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Product zeros relate the sixth and seventh spectral prefixes of a flat Gram.",
        H("Joint bounds on the sixth and seventh prefixes"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-flat-five-by-five-conditional-seven-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_seven_conditional"),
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
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("real-flat-five-by-five-joint-six-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_joint"),
            H("An improved bound on the sixth eigenvalue prefix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For a real positive semidefinite Gram on two five-dimensional factors " +
                    "with identity quadratic values on every real product, the sum of the " +
                    "six largest raw eigenvalues is at most (1001 + 60 square root of 2) / 50.")),
                Paragraph(Text(
                    "The strict rational sixth-prefix bound below implies this estimate."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("real-flat-five-by-five-rational-six-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_rational"),
            H("A strict rational bound on the sixth eigenvalue prefix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For the same real positive semidefinite product-flat Gram, the six " +
                    "largest raw eigenvalues sum to strictly less than 271437/12500.")),
                Paragraph(Text(
                    "Use the seventh eigenvalue as the squared operator norm bound on both " +
                    "tails. The sixth-tail dual estimate and the seventh-tail product " +
                    "compression then share this parameter. Rational square inequalities " +
                    "exclude the proposed lower endpoint for the sixth prefix."))),
            DescribeRole.Theorem))));
}
