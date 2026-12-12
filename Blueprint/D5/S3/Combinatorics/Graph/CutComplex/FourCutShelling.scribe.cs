using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class FourCutShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling";
    private const string SameMinimum = "D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum";
    private const string CutShelling = "D5/S3/Combinatorics/Graph/CutComplex/CutShelling";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Four-cut shellability for finite simple graphs of maximum degree at most three with no four-cycle.",
            "evidence-not-specified-by-formal-manifest"),
        H("Four-cut shellability in graphs of maximum degree three"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-cut-shelling-of-subcubic-graph"),
                DeclarationHandle.Create(Module + ".hasCutShelling_four_of_maxDegree_le_three"),
                H("A finite subcubic graph with no four-cycle has a shellable four-cut complex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let G be a finite simple graph of maximum degree at most three with "
                        + "no four-cycle, in the sense of "), Ref(CutShelling + ".NoFourCycle"),
                        Text(". Then G has a four-cut shelling, including the void case. The Lean theorem "
                            + "takes decidable vertex equality and adjacency. It chooses a vertex order "
                            + "internally from finiteness.")),
                    Paragraph(Text("Order disconnected four-sets first by their least vertex and then by "
                        + "their neighbor and tail comparison at that vertex. When the minima differ, "
                        + "insert the earlier minimum into the later set. If every one-vertex replacement "
                        + "connected the induced graph, the inserted vertex would have four neighbors "
                        + "or the graph would have a four-cycle.")),
                    Paragraph(Text("When the minima agree, "),
                        Ref(SameMinimum + ".exchange_same_minimum"),
                        Text(" supplies a replacement in that block. The combined exchanges give the "
                            + "facet order by "),
                        Ref(CutShelling + ".hasCutShelling_iff_exists_exchange_order"),
                        Text("."))),
                DescribeRole.Theorem))));
}
