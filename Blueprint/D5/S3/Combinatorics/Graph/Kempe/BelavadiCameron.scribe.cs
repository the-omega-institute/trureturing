using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kempe;

internal sealed class BelavadiCameronDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/belavadicameron2025kempe");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Belavadi and Cameron's C4-free branch has counterexamples for every palette slack.",
        H("Belavadi–Cameron Question 1 for induced-C₄-free graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "Claim"),
                H("Uniform palette slack for the induced-C₄-free class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The C₄ branch of Question 1 on page 10 asks for one nonnegative integer c " +
                    "such that every pair of proper colorings from a palette of size k + c is " +
                    "Kempe equivalent on every finite k-colorable graph with no induced C₄ for positive k. " +
                    "A proper coloring can leave labels unused."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("counterexample"),
                DeclarationHandle.Create(Prefix + "counterexample"),
                H("Three-colorable graphs with separated colorings for arbitrary slack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For slack c take m = max(4, c + 3) and k = m − c. Start from the direct " +
                        "product of the complete graphs on m and three vertices. Both coordinates " +
                        "differ on each edge, so each coordinate gives a proper coloring after " +
                        "projection from the prime cyclic cover.")),
                    Paragraph(Text(
                        "For first-coordinate labels i and j, the corresponding base subgraph " +
                        "is the six-cycle through (i,0), (j,1), (i,2), (j,0), (i,1), and (j,2). " +
                        "The prime cover makes its preimage connected. All colorings reachable " +
                        "from the first-coordinate coloring are global permutations and use all " +
                        "m labels. The second-coordinate coloring uses only three, so these two " +
                        "colorings occupy distinct Kempe classes with palette k + c.")),
                    Paragraph(Text(
                        "The cover has no ordinary four-cycle. Any induced copy of C₄ would also " +
                        "give an ordinary copy."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("No uniform palette slack exists for induced-C₄-free graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For the proposed slack, apply the counterexample, widen the three-color " +
                    "palette to k, and use the two separated colorings to contradict the claimed " +
                    "single class. This answers the C₄ branch."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("belavadi-cameron-question-one-induced-c4"),
                    ResolutionKind.Refuted)))));
}
