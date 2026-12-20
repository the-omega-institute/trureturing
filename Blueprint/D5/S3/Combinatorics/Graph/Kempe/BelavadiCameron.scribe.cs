using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kempe;

internal sealed class BelavadiCameronDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/belavadicameron2025kempe");
    private static readonly LibraryNoteRef Product =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/demeyer2025recolouring");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Belavadi and Cameron's C4-free branch has three-colorable counterexamples for every palette slack at k = 3.",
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
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source, Product),
                Blocks(
                    Paragraph(Text(
                        "Fix k = 3 and take m = 3 + c. De Meyer, Legrand-Duchesne, León, Planken " +
                        "and Tamitegama use the tensor product K₃ × Kₘ and its two coordinate " +
                        "colorings in the proof of Theorem 4(ii), §3.3 of arXiv:2502.10147v1. " +
                        "Their frozen-coloring criterion in §1.1 (also used in §2, Lemma 2.1) " +
                        "preserves the color partition under Kempe changes. Belavadi and Cameron's " +
                        "Lemma 1 gives the partition obstruction and their Lemma 3 and Corollary 1 " +
                        "already settle zero slack for induced-C₄-free graphs. " +
                        "The present construction uses the product with the " +
                        "coordinates transposed and pulls its two proper colorings back along a " +
                        "prime cyclic cover.")),
                    Paragraph(Text(
                        "For first-coordinate labels i and j, the corresponding base subgraph " +
                        "is the six-cycle through (i,0), (j,1), (i,2), (j,0), (i,1), and (j,2). " +
                        "The constructed cover makes its preimage connected. All colorings reachable " +
                        "from the first-coordinate coloring are global permutations of it. " +
                        "The vertices ((0,0),0) and ((0,1),0) share the first-coordinate color " +
                        "and have distinct second-coordinate colors even after embedding them " +
                        "in the larger palette. Hence the two colorings have different partitions " +
                        "and are Kempe inequivalent for every m ≥ 3.")),
                    Paragraph(Text(
                        "For m ≥ 4 the base product contains an induced C₄ (two distinct rows " +
                        "and two disjoint pairs of columns). The prime cyclic lift supplies the " +
                        "four-cycle exclusion while preserving the frozen partition. Any induced " +
                        "copy of C₄ would also give an ordinary copy. Literature priority beyond " +
                        "the cited construction and scoped search is unverified."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("No uniform palette slack exists for induced-C₄-free graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source, Product),
                Blocks(Paragraph(Text(
                    "For the proposed slack, apply the counterexample with k = 3 and use the two " +
                    "separated colorings with palette 3 + c to contradict the claimed single class. " +
                    "This answers the C₄ branch."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("belavadi-cameron-question-one-induced-c4"),
                    ResolutionKind.Refuted)))));
}
