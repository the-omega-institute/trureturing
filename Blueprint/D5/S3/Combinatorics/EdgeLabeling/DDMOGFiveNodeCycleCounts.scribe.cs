using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFiveNodeCycleCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five-node ornaments of common lengths three, four and five need at least seven, five and four cycles, respectively.",
        H("Minimum cycle counts for five-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-node-minimum-cycle-counts"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts"),
            H("Least counts of triangles, squares and pentagons"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Question 1.9 fixes the common directed-cycle length L and the attachment count. "
                    + "The set fiveNodeCycleCounts(L) consists of counts p for which some finite oriented DDM "
                    + "base G of order n with a specified consecutive DDM labeling admits the ornament. "
                    + "The labels on the p disjoint directed L-cycles biject onto n+1 through n+pL. "
                    + "The unshifted weighted sum keeps both original arc sets and labelings, is oriented and "
                    + "DDM, and has cross arcs at exactly five distinct base vertices. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>")),
                Paragraph(Text("The internal weight is the predecessor label minus the successor label. "
                    + "At each of the five positive magnitudes, the two sign sides have equal label sums. "
                    + "The magnitudes lie in 1 through n, so n is at least five. Distinct positive labels "
                    + "force at least three vertices per class, giving pL at least 15. "
                    + "At equality every class has one singleton side. The sum of all labels is twice the "
                    + "sum of those five distinct singleton labels, at most 2(5n+65). But the total is "
                    + "15n+120, which exceeds 10n+130 for n at least five. "
                    + "This rules out five triangles and three pentagons by the same bound.")),
                Paragraph(Text("Six triangles use 18 consecutive labels whose sum is 18n+171, an odd number. "
                    + "Summing the balanced sign sides gives an even total, so triangles require at least seven cycles. "
                    + "Pentagons require at least four because pL exceeds 15.")),
                Paragraph(Text("In every directed square, moving two positions swaps the predecessor and successor "
                    + "and changes the sign of the weight. This involution gives equal sign counts at each "
                    + "magnitude. Every balanced class has at least four vertices, so squares need at least "
                    + "twenty labels and at least five cycles.")),
                Paragraph(Text("Seven triangles attain the bound on the consecutively labeled edgeless base of "
                    + "order seven. Five squares and four pentagons attain their bounds on the consecutively "
                    + "labeled edgeless base of order five. "
                    + "[Seven triangles](DDMOGFiveNodeFamilies.md) · "
                    + "[Five squares](DDMOGFiveNodeFiveCycles.md) · [Four pentagons](DDMOGFiveNodeFourCycles.md)"))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-five-node-cycle-counts"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var length = F.Id("L");
        var minimum = Call("ite", Eq(length, D(3)), D(7),
            Call("ite", Eq(length, D(4)), D(5), D(4)));
        var least = Call("IsLeast", Call("fiveNodeCycleCounts", length), minimum);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("L"), F.Id("Nat"),
            Implies(Le(D(3), length), Implies(Le(length, D(5)), least)));
    }

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
