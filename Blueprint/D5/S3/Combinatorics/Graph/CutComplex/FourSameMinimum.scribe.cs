using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class FourSameMinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Exchange for disconnected four-sets with a common least vertex.",
            "evidence-not-specified-by-formal-manifest"),
        H("Exchange within a common minimum"),
        Blocks(
            Definition("first-difference", "FirstDifference", "First difference of two sets",
                "Some element of the first set outside the second has rank smaller than every "
                + "element of the second outside the first."),
            Definition("one-neighbor-rank", "oneNeighborRank", "Tail rank for a single neighbor",
                "For a sole neighbor b of the minimum within the deleted set, rank each tail vertex "
                + "by its adjacency to b and then by the vertex order. Nonneighbors of b come first."),
            Definition("minimum-neighbors", "minimumNeighbors", "Neighbors within the deleted set",
                "Select the vertices of the set that are adjacent to the specified minimum u."),
            Definition("minimum-tail", "minimumTail", "Tail of a deleted set",
                "Remove u and its neighbors from the deleted set."),
            Definition("tail-before", "TailBefore", "Tail comparison for a fixed neighbor set",
                "Compare tails by first difference in oneNeighborRank when the common neighbor set "
                + "is a singleton. For every other neighbor set, use first difference in vertex order."),
            Definition("same-minimum-before", "SameMinimumBefore", "Comparison at a common minimum",
                "Compare neighbor counts first, then neighbor sets by first difference in vertex order. "
                + "When the neighbor sets agree, use the tail comparison."),
            Definition("same-minimum-exchange", "SameMinimumExchange", "Exchange witness in the block",
                "The witness U is a disconnected four-set containing u and contained in S ∪ T. "
                + "It precedes T in the comparison at u and satisfies U ∖ T = {w} for some w ∈ S ∖ T. "
                + "Containment in S ∪ T keeps u least whenever u is least in both inputs."),
            Describe.Lean(
                DescribeId.Create("exchange-at-common-minimum"),
                DeclarationHandle.Create(Module + ".exchange_same_minimum"),
                H("Exchange for compared four-sets containing u"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let S and T be disconnected four-sets containing u, with S before T "
                        + "in the comparison at u. The theorem assumes the neighbors of u form a finite "
                        + "type, u has degree at most three, and the simple graph has no four-cycle.")),
                    Paragraph(Text("Equal neighbor sets reduce the exchange to the tail comparison. "
                        + "Different neighbor sets use the mixed-neighbor exchange. Both cases produce "
                        + "a witness satisfying "), Ref(Module + ".SameMinimumExchange"), Text("."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title, string narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(narrative))), DescribeRole.Definition);
}
