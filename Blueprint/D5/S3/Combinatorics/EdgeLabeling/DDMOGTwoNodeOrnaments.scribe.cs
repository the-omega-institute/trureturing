using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGTwoNodeOrnamentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common cycle length with two attachment nodes for every positive cycle count.",
        H("Minimum lengths for two-node cycle ornaments"),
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

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
