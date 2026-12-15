using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.LymRankThree;

internal sealed class LymRankThreeLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/LymRankThree/LowerBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Ordered edge and triangle counts give a uniform rank-three weight lower bound.",
            "unbounded-symbolic-proof"),
        H("A uniform lower bound for rank three"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-weight-bound"),
                DeclarationHandle.Create(Module + ".lymWeight_ge_half_sub_inv"),
                H("Finite lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every finite ground set of size N ≥ 3, every maximal antichain of rank at most three"
                        + " has LYM weight at least 1/2 − 1/N.")),
                    Paragraph(Text(
                        "In the nonempty active set case, let m be the number of active vertices, t = m/N and p ="
                        + " D/m², where D counts ordered absent pairs. Each selected active pair contributes two"
                        + " ordered pairs, and each selected triple accounts for six ordered triangles. The rank-one"
                        + " contribution is 1 − t.")),
                    Paragraph(Text(
                        "The pair count gives a lower estimate of t²(1 − p) − 1/N, using m ≤ N. The ordered"
                        + " triangle bound gives a contribution at least t³ max(0, p(2p − 1)). The sum before the"
                        + " error term is at least 1/2, by splitting at p = 1/2 and completing the square for p above"
                        + " 1/2.")),
                    Paragraph(Text(
                        "An empty member forces weight one. The case with no active vertices follows directly from"
                        + " the rank counts. The error is uniform in the active set size."))),
                DescribeRole.Theorem))));
}
