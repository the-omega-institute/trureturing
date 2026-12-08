using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class FourNodeOrnamentFamiliesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For five or more directed cycles, the minimum common length with four attachment nodes is three or four.",
        H("Minimum lengths for four-node cycle ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-node-families"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five"),
            H("Minimum lengths for five or more directed cycles"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Question 1.10 takes the minimum common length L of p disjoint directed cycles. "
                    + "Here p is at least five and exactly four base vertices are incident to the cycles. "
                    + "FourNodeLengths(p) ranges over all finite oriented DDM bases G with a specified "
                    + "consecutive DDM labeling g. For a base of order n the cycle vertices must be "
                    + "labeled bijectively by n+1 through n+pL, and the combined labeling on the "
                    + "unshifted weighted sum must be DDM. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("For a cycle vertex the internal weight is its predecessor label minus its "
                    + "successor label. These weights give the attachment magnitudes and the cross-arc directions. "
                    + "At each magnitude the labels of the positive and negative classes must sum equally. "
                    + "The sum of all ornament labels is therefore even. For triangles with p congruent "
                    + "to two modulo four it is odd at every base order.")),
                Paragraph(Text("For five triangles the possible magnitudes are 1 through 14. A complete "
                    + "enumeration chooses four magnitudes, partitions the fifteen offsets into triples "
                    + "by taking the least unused offset first, and tests both orientations of each triple. "
                    + "For each magnitude the balance equation is affine in the base order. If a signed "
                    + "count is nonzero it fixes the only possible order. If all signed counts vanish, "
                    + "the signed offset sums alone decide balance. Kernel reduction excludes all candidates.")),
                Paragraph(Text("Four quadrilaterals use all four magnitudes and may be extended by single "
                    + "quadrilaterals. To attain triangles at multiples of four, place the four-triangle block "
                    + "on magnitudes 1, 2 and 3 before a four-triangle block on magnitudes 2 and 4. "
                    + "The seven- and nine-triangle seeds balance at base orders seven and four, respectively. "
                    + "Appending copies of the first four-triangle block extends all three triangle families. "
                    + "Every appended block has zero signed counts and offset sums, so a uniform shift "
                    + "preserves its balance. At each attaining order the rows work for every labeled "
                    + "oriented DDM base, including the edgeless base."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-four-node-five-or-more"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var condition = new Formula.Logic(
            new Formula.Relation(p, FormulaRelationOperator.Equal, D(5)),
            FormulaLogicOperator.Or,
            new Formula.Relation(Call("mod", p, D(4)), FormulaRelationOperator.Equal, D(2)));
        var least = Call("IsLeast", Call("FourNodeLengths", p), Call("ite", condition, D(4), D(3)));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"), F.Id("Nat"),
            new Formula.Logic(new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, p),
                FormulaLogicOperator.Implies, least));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
