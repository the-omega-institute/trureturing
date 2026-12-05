using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFiveNodeSixCycleCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four directed six-cycles attain the minimum for five attachment vertices.",
        H("Minimum count of directed six-cycles with five attachment vertices"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-node-six-cycle-minimum-count"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeSixCycleCounts.fiveNode_sixCycle_minimum_count"),
            H("Four directed six-cycles are necessary and sufficient"),
            StatementSource.FromAuthor(Disp(Call("IsLeast", Call("fiveNodeCycleCounts", D(6)), D(4)))),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the L = 6, s = 5 case of Question 1.9 of arXiv:2611.10196v1. "
                    + "The feasible counts p range over finite oriented difference distance magic bases "
                    + "with their specified bijective labelings by 1 through n. Label the p vertex-disjoint "
                    + "directed six-cycles bijectively by n+1 through n+6p. The unshifted weighted sum "
                    + "must be defined, retain both internal arc sets and labelings, and give an oriented "
                    + "graph whose combined labeling is difference distance magic. Exactly five distinct "
                    + "base vertices must meet cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>")),
                Paragraph(Text("The five attachment vertices correspond to five positive magnitudes of "
                    + "the internal weights. The sums of the ornament labels with opposite signs agree "
                    + "within each magnitude class. Since the labels are positive and distinct, each class "
                    + "needs at least three labels. DDMOGFiveNodeCycleCounts.labelCount_ge then gives "
                    + "6p at least 15, so p is at least three. Feasibility with p = 3 would make six a "
                    + "feasible common length for three cycles, but "
                    + "DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum bounds that length below by seven.")),
                Paragraph(Text("On the edgeless base labeled 1 through 5, the cycles have cyclic label rows "
                    + "(6,8,11,9,7,13), (24,28,27,29,25,26), (10,12,14,17,15,16), and (18,20,19,23,21,22). "
                    + "The internal weight is the predecessor label minus the successor label. Each "
                    + "ornament vertex with positive weight sends an arc to the base vertex labeled by "
                    + "its magnitude. Each one with negative weight receives an arc from that base "
                    + "vertex. The join has 29 vertices, 24 cycle arcs and 24 cross arcs. The five "
                    + "magnitudes occur and the sums on each sign side at magnitudes 1 through 5 are "
                    + "75, 47, 47, 19, and 22, so every joined weight is zero.")),
                Paragraph(Text("For a base of order n at least five, adding n−5 to every ornament label "
                    + "preserves each internal weight and gives the required consecutive interval. "
                    + "The two sign classes have four labels each at magnitude one and two each at "
                    + "every other magnitude from two through five. Thus the two sums at each magnitude "
                    + "increase equally, and the same construction works on every such consecutively "
                    + "labeled oriented difference distance magic base with the join still unshifted."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-five-node-length-six"),
                ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
