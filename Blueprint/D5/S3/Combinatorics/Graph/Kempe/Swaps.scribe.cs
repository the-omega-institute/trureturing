using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kempe;

internal sealed class SwapsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kempe/Swaps.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/belavadicameron2025kempe");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected two-color subgraphs confine Kempe moves to global color permutations.",
        H("Kempe swaps and color permutations"),
        Blocks(
            Definition("two-colors", "Two color classes", "twoColors",
                "Take the union of the two color classes as a subset of vertices."),
            Definition("swap", "One Kempe swap", "Swap",
                "Choose two distinct labels and one connected component of their induced subgraph. " +
                "Exchange those labels on its support and leave the other vertices fixed. The " +
                "source and target are proper colorings into the same palette."),
            Definition("equivalent", "Kempe equivalence", "Equivalent",
                "Take the reflexive transitive closure of the swap relation. Reversing a swap keeps " +
                "the same two-color subgraph and component because their vertex set is preserved."),
            Describe.Lean(DescribeId.Create("exists-perm-of-equivalent"),
                DeclarationHandle.Create(Prefix + "exists_perm_of_equivalent"),
                H("Kempe reachability preserves the coloring up to a permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Belavadi and Cameron's Lemma 1 uses the invariant color partition of a " +
                    "Kempe-frozen coloring. If each two-color induced subgraph is preconnected, every component chosen " +
                    "for a swap contains the entire two-color vertex set. The swap is therefore " +
                    "a global transposition. A permutation of labels preserves the hypothesis " +
                    "by pulling the two chosen labels back through its inverse. Induction on the " +
                    "finite swap sequence composes the successive transpositions."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
