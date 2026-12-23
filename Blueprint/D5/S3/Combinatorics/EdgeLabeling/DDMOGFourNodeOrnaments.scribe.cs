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
                    + "its order. The attachment predicate means that two disjoint directed "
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
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-four-node-two-cycles"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var labeling = F.Id("g");
        var length = F.Id("L");
        var order = Le(D(4), Apply(Qualified("Fintype", "card"), vertices));
        var attainment = Implies(order, Attachment(graph, labeling, D(8)));
        var feasible = And(Le(D(3), length), Attachment(graph, labeling, length));
        var exclusion = All("L", F.Id("Nat"), Implies(feasible, And(order, Le(D(8), length))));
        var hypotheses = Implies(Apply(Qualified("Std", "Asymm"),
            Apply(Qualified("Digraph", "Adj"), graph)),
            Implies(Call("IsDDMLabeling", graph, labeling), And(attainment, exclusion)));
        return All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", Call("Digraph", vertices),
                All("g", new Formula.TypeArrow(vertices, F.Id("Int")), hypotheses))));
    }

    private static Formula Attachment(Formula graph, Formula labeling, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), D(2), length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), D(2), length);
        var predicate = Apply(Qualified("WeightedSum", "UnshiftedAttachment"),
            D(4), graph, labeling, cycles, F.Id("h"));
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("h"),
            new Formula.TypeArrow(positions, F.Id("Int")), predicate);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
