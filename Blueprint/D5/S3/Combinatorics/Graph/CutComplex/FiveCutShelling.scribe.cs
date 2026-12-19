using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class FiveCutShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling";
    private const string Cut = "D5/S3/Combinatorics/Graph/CutComplex/CutShelling";
    private const string Same = "D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum";
    private const string Mixed = "D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Five-cut shellability of subcubic graphs without four- or five-cycles.",
            "evidence-not-specified-by-formal-manifest"),
        H("Shellability of the five-cut complex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("five-cut-shelling"),
                DeclarationHandle.Create(Module + ".hasCutShelling_five_of_maxDegree_le_three"),
                H("Five-cut shellability under a degree bound and two cycle exclusions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A finite simple graph with decidable vertex equality and adjacency, "
                        + "maximum degree at most three, no four-cycle, and no five-cycle through any "
                        + "vertex has a shellable five-cut complex, including the void case.")),
                    Paragraph(Text("Order the disconnected five-sets by least vertex and then by "
                        + "neighbors, contacts, and free vertices. A blocked insertion of a smaller "
                        + "least vertex forces a five-cycle through the inserted vertex under the "
                        + "degree bound. Sets with the same least vertex use "),
                        Ref(Same + ".exchange_same_neighbors"), Text(" or "),
                        Ref(Mixed + ".exchange_mixed_neighbors"), Text(".")),
                    Paragraph(Text("The resulting exchange order gives a ridge shelling through "),
                        Ref(Cut + ".hasCutShelling_iff_exists_exchange_order"), Text("."))),
                DescribeRole.Theorem))));
}
