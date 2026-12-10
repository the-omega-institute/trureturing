using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveSeventhPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Product zeros control the seventh prefix near the sixth endpoint.",
        H("The conditional seventh prefix gap"),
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
            DescribeRole.Theorem))));
}
