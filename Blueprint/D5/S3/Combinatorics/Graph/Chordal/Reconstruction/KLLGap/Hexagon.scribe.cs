using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap;

internal sealed class HexagonDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real zero-sum subspace of three coordinates with the supremum norm is two-dimensional. Its finite chordal reconstruction lower bounds converge to four thirds.",
        H("The two-dimensional hexagonal lower bound"),
        Blocks(
            Result("dimension", "finrank_pathHexagon", "Dimension of the hexagonal plane",
                "Projection to the first two coordinates is a linear equivalence from the zero-sum subspace to the real coordinate plane. The inverse appends the negative sum of the first two entries."),
            Result("obstruction", "kll_chordal_dim_two_tight", "Strict finite obstruction at every positive tolerance",
                "For each positive tolerance choose a finite chordal graph and a skew gain for which every triangle curl has norm at most one. For every potential p, at least one edge xy has residual ‖g(x,y) + p(x) − p(y)‖ above 4/3 minus the tolerance.",
                "The path-power witness with parameter m forces every potential to have an edge residual of norm at least 4m/(3m+4), while all triangle curls have norm at most one. The third power of a finite path is an interval graph and therefore chordal.",
                "Choose m larger than 16 divided by the tolerance. Cross multiplication yields a strict lower bound above four thirds minus the tolerance. The witness space has real dimension two."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(p => Paragraph(Text(p))).ToArray()), DescribeRole.Theorem);
}
