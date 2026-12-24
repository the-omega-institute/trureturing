using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGTwoNodeOrnamentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common cycle length for every positive cycle count and the least pentagon count with two attachment nodes.",
        H("Minimum lengths and the pentagon count for two-node cycle ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-two-node-minimum-lengths"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths"),
            H("Minimum common cycle length with two attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("TwoNodeLengths(p) contains the feasible common lengths of p disjoint "
                    + "directed cycles attached to exactly two distinct base vertices by the "
                    + "unshifted weighted sum of Definitions 1.4 and 1.5. The base ranges over "
                    + "all finite oriented graphs with a DDM labeling. Its original arcs and labels "
                    + "are retained, and the cycle vertices use the consecutive new labels.")),
                Paragraph(Text("At each cycle vertex the predecessor label minus the successor label "
                    + "gives the internal weight. A positive weight sends an arc to the base vertex "
                    + "labeled by its magnitude, and a negative weight receives an arc from that "
                    + "vertex. Feasibility requires two distinct magnitudes in range and equality "
                    + "of the signed label sums at each. The same correspondence applies to every "
                    + "base labeling and realizes the witnesses on edgeless labeled bases.")),
                Paragraph(Text("The paragraph following Question 1.10 gives the minimum length three "
                    + "for four cycles and two attachment nodes via Theorem 1.6. Theorem 2.4 and "
                    + "Figure 5 attain length eight for a single cycle at every base order n ≥ 4 "
                    + "with the same cyclic label pattern used here up to reversal. Example 2.2 "
                    + "attains length four for two cycles using attachment labels {1, 3}. "
                    + "The classification proves optimality for one and two cycles "
                    + "and gives the exact minimum for every remaining "
                    + "positive count beyond these three cases.")),
                Paragraph(Text("Each magnitude group contains at least three vertices. Parity "
                    + "excludes six vertices and triangles when p is two modulo four. With seven "
                    + "vertices there must be groups of sizes three and four. The four-vertex "
                    + "group has two vertices of each sign, since a singleton cannot balance three "
                    + "distinct labels. The three-vertex group then contributes a nonzero total "
                    + "internal weight, contradicting the sum of the cycle weights.")),
                Paragraph(Text("Every triangle uses an arithmetic progression of step a, with the "
                    + "larger magnitude 2a at the midpoint. For three triangles the one-based "
                    + "midpoint offsets sum to 15. Signed balance would force a midpoint offset m "
                    + "with 2m equal to the base order plus 15. The midpoint plus a is at most 9, "
                    + "and the base order is at least 2a. These bounds are incompatible.")),
                Paragraph(Text("An octagon balances at base order four. The repository's "
                    + "quadrilateral pair balances at base order two with attachment labels {1, 2}. "
                    + "It admits any number of shifted single quadrilaterals with cyclic label "
                    + "offsets (1,3,2,4), the j = 1 specialization of Table 3 and Corollary 2.6 "
                    + "of arXiv:2611.10196v1. Each shifted quadrilateral attaches at label 1. "
                    + "<https://arxiv.org/html/2611.10196v1#S2.T3> "
                    + "<https://arxiv.org/html/2611.10196v1#S2.Thmtheorem6>")),
                Paragraph(Text("The four-triangle block uses consecutive triples with orientations "
                    + "F,R,R,F (forward, reverse, reverse, forward in label order). It is the "
                    + "L = 3 specialization of Aceska–Lort–Ripperger, arXiv:2606.16001v1, "
                    + "Case s = 2. The proof repeats it at base order two or appends it to "
                    + "the five- and seven-triangle seeds at base orders ten and twenty-five, "
                    + "respectively. Appended blocks preserve the two magnitudes "
                    + "and have equal positive and negative counts and offset sums at each magnitude. "
                    + "<https://arxiv.org/html/2606.16001v1#S3.SS1.SSS1>"))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-two-node-ornaments"),
                ResolutionKind.Proved)),
        Describe.Lean(
            DescribeId.Create("ddmog-two-node-pentagon-minimum-count"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count"),
            H("Question 1.9 at L = 5 and s = 2"),
            StatementSource.FromAuthor(Disp(PentagonStatement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Fix the cycle length at five and the number of attachment nodes at two. "
                    + "A count p is feasible, meaning 5 ∈ TwoNodeLengths(p), if some finite "
                    + "oriented DDM base with its specified consecutive DDM labeling admits the "
                    + "ornament. The p disjoint directed pentagons use the labels n+1 through n+5p, "
                    + "where n is the base order. "
                    + "The join is the unshifted weighted sum of Definitions 1.4 and 1.5. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>")),
                Paragraph(Text("Each of the two internal-weight magnitudes needs at least three "
                    + "vertices to balance distinct positive labels on the two sign sides. This excludes "
                    + "zero and one pentagon. Two pentagons have total label sum 10n+55, which is odd. "
                    + "Balance at both magnitudes makes that total even.")),
                Paragraph(Text("The minimum is attained on the edgeless base labeled 1 and 2. "
                    + "In directed order the cycle labels are (3,7,4,5,6), (8,12,9,10,11), "
                    + "and (16,15,14,17,13). The positive and negative label sums agree at each "
                    + "magnitude, with sum 30 at magnitude 1 and 45 at magnitude 2."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-two-node-pentagon-count"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var triangleCase = new Formula.Logic(
            new Formula.Relation(D(4), FormulaRelationOperator.Divides, p),
            FormulaLogicOperator.Or,
            new Formula.Logic(Call("Odd", p), FormulaLogicOperator.And,
                new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, p)));
        var singleCycle = new Formula.Relation(p, FormulaRelationOperator.Equal, D(1));
        var length = Call("ite", singleCycle, D(8), Call("ite", triangleCase, D(3), D(4)));
        var least = Call("IsLeast", Call("TwoNodeLengths", p), length);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"), F.Id("Nat"),
            new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, p),
                FormulaLogicOperator.Implies, least));
    }

    private static Formula PentagonStatement()
    {
        var p = F.Id("p");
        var feasible = new Formula.Relation(D(5), FormulaRelationOperator.MemberOf,
            Call("TwoNodeLengths", p));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var counts = Seq(OpenBrace, p, Sp, InMacro, Sp, naturals, Sp, Mid, Sp, feasible, CloseBrace);
        return Call("IsLeast", counts, D(3));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
