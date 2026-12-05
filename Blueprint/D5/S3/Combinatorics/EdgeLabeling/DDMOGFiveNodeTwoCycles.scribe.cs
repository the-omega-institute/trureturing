using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFiveNodeTwoCyclesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two directed cycles with five attachment nodes have minimum common length ten.",
        H("Minimum length for two-cycle five-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-node-two-cycles-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.twoCycles_fiveNode_minimum"),
            H("Two directed cycles with five attachment nodes"),
            StatementSource.FromAuthor(Disp(Call("IsLeast", Call("fiveNodeLengths", D(2)), D(1, 0)))),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Question 1.10 asks for the least common length L of p disjoint directed cycles "
                    + "forming an s-node ornament. Here p = 2 and s = 5. Feasibility means that some finite "
                    + "oriented base of order n with its specified consecutive difference distance magic (DDM) labeling "
                    + "admits the two vertex-disjoint directed cycles of length L at least three. The cycles are "
                    + "disjoint from the base and bijectively labeled by n+1 through n+2L. The unshifted weighted "
                    + "sum retains both internal arc sets and both labelings, yields an oriented DDM join, and "
                    + "uses exactly five distinct base vertices as endpoints of cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("At each cycle vertex the predecessor label minus the successor label is nonzero. "
                    + "Positive weight k sends an arc to base label k, and negative weight -k receives an arc "
                    + "from base label k. The five distinct magnitudes lie in 1 through n, so n is at least five. "
                    + "Both sign sides at a magnitude have the same label sum. Positivity and distinctness "
                    + "force at least three vertices per class. Thus 2L is at least 15. Balance also makes the "
                    + "total label sum even, whereas at L = 9 that sum is 18n+171.")),
                Paragraph(Text("At L = 8, sixteen labels must form four classes of size three and one of size "
                    + "four. In the four triples the singleton labels sum to the same value as their eight "
                    + "partners. The four largest labels sum to 4n+58 and the eight smallest to 8n+36. "
                    + "The resulting inequality forces n at most five, hence n = 5. A singleton side in the "
                    + "quadruple would give five singleton labels summing to 108, half the total 216, "
                    + "although the five largest labels sum to 95. The class of size four therefore splits "
                    + "two against two.")),
                Paragraph(Text("For labels 6 through 21, choose four singletons and disjoint pairs summing to "
                    + "them, then split the four remaining labels into equal-sum pairs. Lean checks that the "
                    + "enumeration gives eight unsigned partitions and proves that every balanced labeling "
                    + "gives one of them. A signed permutation of magnitudes 1 through 5 gives the weights "
                    + "of the chosen sides. Telescoping the internal weights forces the first four signed "
                    + "entries, one per singleton side, to sum to zero. The row recurrence takes the current "
                    + "label's weight away from the previous label to get the next label. Rotate the row "
                    + "containing 6 to start there and the other row to start at the least unused label. "
                    + "The recurrence is complete after trying each possible second label. It tests distinctness, "
                    + "label membership and both wraparound equations. Lean checks in the kernel that no "
                    + "partition and signed assignment gives both closed rows.")),
                Paragraph(Text("For attainment at n = 5, take the edgeless base labeled 1 through 5 and the "
                    + "cyclic rows (6,15,7,11,8,14,13,12,9,10) and (16,25,19,21,23,18,22,20,17,24). "
                    + "They use 6 through 25 exactly once. At magnitudes 1 through 5 the common sums of "
                    + "the two sign sides are 42, 22, 33, 38 and 20. The weighted sum gives a 25-vertex "
                    + "oriented join with 20 cycle arcs, 20 cross arcs and zero weight at every vertex.")),
                Paragraph(Text("The same rows give an attachment to any consecutively DDM-labeled oriented "
                    + "base of order five. Adding t = n-5 to all their labels preserves internal weights. "
                    + "At magnitude one the positive side has labels 18 and 24, and the negative side has "
                    + "11, 15 and 16. The new sums differ by -t, so these shifted rows fail at every n > 5. "
                    + "Existence with different rows at larger orders remains open here."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-five-node-two-cycles"),
                ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
