using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap;

internal sealed class HighDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dimension-independent reconstruction coefficient four gives explicit König–Lewis–Lin gaps in large dimensions.",
        H("Gaps from the uniform chordal reconstruction bound"),
        Blocks(
            Result("high-dimension", "kll_chordal_gap_high_dimension", "A fixed margin from dimension eighteen",
                "The uniform chordal gain theorem gives a potential with every residual at most four. For d at least eighteen, the lower bound 447/100 on the square root of d+2 gives K_d at least 41/10."),
            Result("square-parameter", "kll_chordal_gap_odd_square", "Quantitative margin at square parameters",
                "For q at least five, q squared minus two is at least twenty-three. The fixed margin of one tenth is at least the reciprocal of 2^42 times q^7. The estimate holds for both parities of q."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()), DescribeRole.Theorem);
}
