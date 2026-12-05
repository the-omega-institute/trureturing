using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFourNodeOrnamentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common length for two directed cycles with four attachment nodes.",
        H("Minimum length for two-cycle four-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-node-two-cycles-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum"),
            H("Two directed cycles with four attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Fix a finite oriented base G and a DDM labeling g, and let n be "
                    + "its order. A(L) means that L is at least three and two disjoint directed "
                    + "L-cycles admit a bijective labeling onto the integers from n+1 through "
                    + "n+2L that makes their unshifted weighted sum with G a DDMOG with exactly "
                    + "four incident base vertices. The sum retains the arcs and labels of G. "
                    + "This is the p = 2, s = 4 case of Question 1.10."
                    + " <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4>"
                    + " <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5>"
                    + " <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("For each cycle vertex, its predecessor label minus its successor "
                    + "label is its internal weight. A positive weight sends an arc to the base "
                    + "vertex with that magnitude as its label, and a negative weight receives "
                    + "an arc from that base vertex. The four magnitudes lie between 1 and n, "
                    + "so n is at least four. The two signed label sums must agree at each "
                    + "magnitude. Each magnitude therefore needs at least three vertices, "
                    + "giving L at least six.")),
                Paragraph(Text("At length six, each magnitude group has three vertices. Its "
                    + "singleton sign side has half the group's total label sum. The four "
                    + "singleton labels must sum to 6n+39. Since each is at most n+12, this "
                    + "forces n at most four. At n = 4 the four distinct singleton labels sum "
                    + "to at most 61, below the required 63. At length seven the total label "
                    + "sum is 14n+105, which is odd, whereas sign balance forces it to be even.")),
                Paragraph(Text("At length eight the consecutive offsets run in cyclic order "
                    + "(1,8,3,6,2,7,5,4) and (12,13,15,10,14,11,16,9). Their absolute "
                    + "weights have support {1,2,3,4}. Each magnitude occurs twice per sign "
                    + "and has equal offset sums for both signs. Adding n to every offset "
                    + "preserves the weights and signed balance. For every n at least four, "
                    + "the four magnitudes locate four distinct vertices of the fixed base. "
                    + "<https://github.com/the-omega-institute/trureturing/issues/40063>")),
                Paragraph(Text("Corollary 2.9 of the preprint gives common length four as the "
                    + "minimum for p = 4 and s = 4."
                    + " <https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9>"))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var length = F.Id("L");
        var order = new Formula.Relation(D(4), FormulaRelationOperator.LessThanOrEqual, n);
        var attainment = new Formula.Logic(order, FormulaLogicOperator.Implies, Feasible(D(8)));
        var bounds = new Formula.Logic(order, FormulaLogicOperator.And,
            new Formula.Relation(D(8), FormulaRelationOperator.LessThanOrEqual, length));
        var exclusion = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("L"), F.Id("Nat"),
            new Formula.Logic(Feasible(length), FormulaLogicOperator.Implies, bounds));
        return new Formula.Logic(attainment, FormulaLogicOperator.And, exclusion);
    }

    private static Formula Feasible(Formula length) => new Formula.Apply(F.Id("A"), [length]);
}
