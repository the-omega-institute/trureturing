using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap;

internal sealed class CliqueWeightDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered adjacent mass of a finite graph is bounded by the Motzkin–Straus coefficient determined by its clique number.",
        H("Ordered mass and clique number"),
        Blocks(
            Result("weighted-clique", "orderedAdjWeight_le_clique", "Motzkin–Straus bound for arbitrary nonnegative weights",
                "If the total mass is zero, every weight vanishes. Otherwise divide each vertex mass by the positive total, obtaining a probability simplex point.",
                "Diagonal terms and the ordered edges of the complementary graph partition all ordered pairs together with the original edges. Apply the frozen unpenalized simplex minimum on the complementary graph. Its independence number is the original graph's clique number. Rescale the inequality by the square of the total mass."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(p => Paragraph(Text(p))).ToArray()), DescribeRole.Theorem);
}
