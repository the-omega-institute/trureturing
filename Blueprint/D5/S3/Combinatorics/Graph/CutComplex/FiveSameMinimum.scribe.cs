using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class FiveSameMinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Exchange of disconnected five-sets with fixed minimum neighbors.",
            "evidence-not-specified-by-formal-manifest"),
        H("Exchange with fixed minimum neighbors"),
        Blocks(
            Definition("touches", "Touches", "Adjacency to a set",
                "A vertex touches a set if it is adjacent to one of its members."),
            Definition("minimum-contacts", "minimumContacts", "Contacts of the minimum's neighbors",
                "Among the vertices of the deleted set distinct from u and nonadjacent to u, "
                + "take those that touch the neighbors of u in that set."),
            Definition("minimum-free", "minimumFree", "Free vertices",
                "Take the remaining vertices of the tail, which miss every neighbor of u in the set."),
            Definition("free-rank", "freeRank", "Order of free vertices",
                "Use vertex order. When the neighbor set and the contact set each have one member, "
                + "put the vertices nonadjacent to the sole contact first."),
            Definition("size-then-lex", "SizeThenLex", "Comparison of finite subsets",
                "Compare cardinality first. For equal sizes the least vertex in the symmetric "
                + "difference belongs to the earlier set."),
            Definition("same-minimum-before", "SameMinimumBefore", "Comparison at u",
                "Compare the neighbor sets by size and lexicographic order. If they agree, compare "
                + "the contact sets the same way. If those agree, compare the free sets using their rank."),
            Definition("same-minimum-exchange", "SameMinimumExchange", "Exchange at u",
                "Find a disconnected five-set U containing u, contained in S ∪ T and earlier than T "
                + "in the comparison at u. Require U ∖ T = {x} for some x ∈ S ∖ T."),
            Describe.Lean(
                DescribeId.Create("reconstruct-free"),
                DeclarationHandle.Create(Module + ".reconstruct_free"),
                H("Reconstruction from the three parts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite set containing u is the union of {u}, its neighbors of u, "
                    + "its contacts, and its free vertices. This decomposition identifies the set "
                    + "from the three parts in the comparison at u."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exchange-same-neighbors"),
                DeclarationHandle.Create(Module + ".exchange_same_neighbors"),
                H("Exchange for equal neighbor sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a finite linearly ordered simple graph with decidable adjacency, "
                        + "suppose every vertex has degree at most three and there is no four-cycle. "
                        + "If S and T are disconnected five-sets containing u with identical neighbor "
                        + "sets at u, and S precedes T at u, they satisfy "),
                        Ref(Module + ".SameMinimumExchange"), Text(".")),
                    Paragraph(Text("The proof compares the contact sets first. When there is one "
                        + "neighbor and one contact and the free sets are pairs, the free-set exchange "
                        + "uses the one-neighbor tail exchange."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title, string narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(narrative))), DescribeRole.Definition);
}
