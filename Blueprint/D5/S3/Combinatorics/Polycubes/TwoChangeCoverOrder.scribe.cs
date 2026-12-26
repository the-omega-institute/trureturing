using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class TwoChangeCoverOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-row membership sides determine the existence of a two-change cover order.",
        H("Two-change cover orders and cyclic neighbors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("membership-side"),
                DeclarationHandle.Create(Module + ".membershipSide"),
                H("Rows on one side of a membership mask"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an occupied membership mask and a Boolean value, take the cover rows "
                    + "whose membership bit in that mask has that value."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("forced-neighbors"),
                DeclarationHandle.Create(Module + ".forcedNeighbors"),
                H("The graph of forced cyclic neighbors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use every cover row as a vertex. Two distinct rows are adjacent if some "
                    + "occupied mask has a membership side consisting of exactly those two rows. "
                    + "A mask with two rows on each side contributes both pairs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("grouped-two-change-order-iff"),
                DeclarationHandle.Create(Module + ".grouped_two_change_order_iff"),
                H("A degree and cycle criterion for two-change orders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the cover contain at least three rows. Assume that every occupied "
                        + "membership mask has a side with at most two rows. There is a bijective "
                        + "linear order of the rows in which every membership bit changes at most "
                        + "twice if and only if the forced-neighbor graph has degree at most two "
                        + "at each vertex and is acyclic or is a cycle on all the cover rows.")),
                    Paragraph(Text(
                        "On closing the order into a circle, each mask has equally many entries "
                        + "and exits. The closing edge adds at most one change, so the bound of "
                        + "two is equivalent for the linear order and the circle. A side of size "
                        + "zero or one imposes no restriction. A side of size two has two exits "
                        + "unless its rows are cyclic neighbors, in which case it has one.")),
                    Paragraph(Text(
                        "Every forced edge must belong to the candidate circle. A cycle of forced "
                        + "edges uses both incident circle edges at each of its rows and therefore "
                        + "covers the entire circle. In the acyclic case, connect endpoints of "
                        + "different components while preserving degree at most two. A maximal "
                        + "such extension is a spanning path, which can be closed into a circle."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/LinearForests/TreePathCuts")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/IntervalRowFiber"))
        ]));
}
