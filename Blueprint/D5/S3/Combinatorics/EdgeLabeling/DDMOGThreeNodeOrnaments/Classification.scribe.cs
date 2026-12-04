using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments;

internal sealed class ThreeNodeOrnamentClassificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For at least four directed cycles, the minimum common length with three attachment nodes is three or four.",
        H("Minimum lengths for three-node cycle ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-three-node-classification-ge-four"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four"),
            H("Minimum lengths for four or more directed cycles"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The set ThreeNodeLengths(p) contains the feasible common lengths "
                    + "for p directed cycles under the unshifted weighted sum with exactly three "
                    + "attachments. The result covers every p at least four. The minimum is three "
                    + "for a multiple of four or an odd p at least seven, and four otherwise.")),
                Paragraph(Text("The four-triangle block uses magnitudes 1, 2 and 3. For each magnitude "
                    + "both the signed counts and signed offset sums vanish. Appending a shifted copy "
                    + "preserves balance and adds four cycles. Triangle constructions at seven and nine "
                    + "cover the two odd residue classes. Four-cycle blocks supply the upper bound four "
                    + "for five or more cycles.")),
                Paragraph(Text("The sum of all ornament labels must be even. For triangles and p "
                    + "congruent to two modulo four, the sum is odd at every base order. "
                    + "A complete finite check excludes five triangles, including the possibilities "
                    + "with unequal numbers of labels of each sign."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-three-node-four-or-more"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var condition = new Formula.Logic(
            new Formula.Relation(D(4), FormulaRelationOperator.Divides, p),
            FormulaLogicOperator.Or,
            new Formula.Logic(Call("Odd", p), FormulaLogicOperator.And,
                new Formula.Relation(D(7), FormulaRelationOperator.LessThanOrEqual, p)));
        var least = Call("IsLeast", Call("ThreeNodeLengths", p), Call("ite", condition, D(3), D(4)));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"), F.Id("Nat"),
            new Formula.Logic(new Formula.Relation(D(4), FormulaRelationOperator.LessThanOrEqual, p),
                FormulaLogicOperator.Implies, least));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
