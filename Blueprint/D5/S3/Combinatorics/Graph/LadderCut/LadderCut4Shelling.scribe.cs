using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class LadderCut4ShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling";
    private const string Order = "D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order";
    private const string CutShelling = "D5/S3/Combinatorics/Graph/CutComplex/CutShelling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-cut shellability of circular and Möbius ladders at every size at least five.",
        H("Shelling the four-cut complexes of circular and Möbius ladders"),
        Blocks(Describe.Lean(
            DescribeId.Create("circular-and-mobius-ladder-four-cut-shellability"),
            DeclarationHandle.Create(Module + ".rowGraph_hasCutShelling_four"),
            H("Question 9.3 at k = 4 for both seams and every n ≥ 5"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For every natural number n ≥ 5, the four-cut complex of the "
                    + "physical row graph is shellable for both Boolean seams. The false "
                    + "seam closes the two rows separately to form the circular ladder, "
                    + "and the true seam crosses the two rows to form the Möbius ladder. "
                    + "Facets are the complements of disconnected induced four-sets.")),
                Paragraph(Text("In "), Ref(Order + ".fourCutOrder"),
                    Text(", an earlier set S and later set T admit an earlier U with "
                        + "U ∖ T = {w} for a vertex w in S ∖ T. If the minima differ, "
                        + "inserting the earlier minimum works away from the two blocked "
                        + "targets. Those targets admit exchanges with another vertex. "
                        + "Within a minimum block, the proof uses the neighbor and tail "
                        + "comparisons and the local bounds on common neighbors. The "
                        + "seam target comes last in that block and has its own repair.")),
                Paragraph(Text("Taking complements, the singleton difference becomes a "
                    + "ridge of the facet indexed by T that contains its intersection "
                    + "with the facet indexed by S. Apply "),
                    Ref(CutShelling + ".hasCutShelling_iff_exists_exchange_order"), Text("."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("agarwal-basak-dubey-ghosh-ladder-cut4-shellability"),
                ResolutionKind.Proved)))));
}
