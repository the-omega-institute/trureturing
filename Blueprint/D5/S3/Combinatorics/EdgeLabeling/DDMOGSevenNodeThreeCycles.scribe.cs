using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGSevenNodeThreeCyclesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three directed cycles have attained minimum common length eight with seven attachment nodes.",
        H("Minimum length for three-cycle seven-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-seven-node-three-cycles-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum"),
            H("Three directed cycles with seven attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the p = 3, s = 7 case of Question 1.10 in arXiv:2611.10196v1. "
                    + "The base is a finite oriented digraph G of order n with its specified consecutive DDM labeling g. "
                    + "The ornament consists of three disjoint simple directed cycles of common length L at least three. "
                    + "The labeling h uses the integers n+1 through n+3L once each. The unshifted weighted sum retains "
                    + "the internal arcs and labels of the base and the ornament. The join is oriented, its combined "
                    + "labeling is DDM, and exactly seven distinct base vertices meet a cross arc. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("At each cycle vertex, the predecessor label minus the successor label gives "
                    + "a nonzero internal weight. A positive weight sends a cross arc to the base vertex "
                    + "labeled by its magnitude. A negative weight receives a cross arc from that base vertex. "
                    + "The seven distinct magnitudes lie in 1 through n, so n is at least seven. Each magnitude "
                    + "class balances its positive and negative label sums. Distinct positive labels force at "
                    + "least three labels per class, so 3L is at least 21. At L = 7 all classes are triples, "
                    + "each of total label sum twice its singleton-side label. These seven labels are distinct, "
                    + "and the seven largest labels have sum 7n + 126. The total label sum 21n + 231 exceeds "
                    + "2(7n + 126) for n at least seven. Thus L is at least eight.")),
                Paragraph(Text("At n = 8 the cyclic rows are (9,24,13,32,18,26,11,28), "
                    + "(10,29,17,31,12,25,15,21), and (14,20,19,27,16,30,22,23). At magnitudes 2 through 8 "
                    + "the equal sign-side sums, in order, are 28, 41, 24, 52, 30, 48, and 23.")),
                Paragraph(Text("At n = 9 the cyclic rows are (10,11,19,20,13,15,16,18), "
                    + "(12,25,17,31,14,24,21,30), and (22,28,23,32,27,33,26,29). At magnitudes 1, 3, 4, 5, 6, 7, "
                    + "and 9 the equal sign-side sums, in order, are 55, 31, 55, 25, 38, 24, and 30.")),
                Paragraph(Text("Each table applies to every specified labeled oriented DDM base of its order. "
                    + "With either edgeless base the join has 24 cycle arcs and 24 cross arcs, with zero weight "
                    + "at every vertex. Attainment at length eight for base order seven remains open."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-seven-node-three-cycles"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var labeling = F.Id("g");
        var length = F.Id("L");
        var order = Apply(Qualified("Fintype", "card"), vertices);
        var graphType = Call("Digraph", vertices);
        var labelType = new Formula.TypeArrow(vertices, F.Id("Int"));
        var oriented = Apply(Qualified("Std", "Asymm"), Apply(Qualified("Digraph", "Adj"), graph));
        var ddm = Call("IsDDMLabeling", graph, labeling);
        var octagons = Attachment(graph, labeling, D(8));
        var attainment = Implies(Or(Equal(order, D(8)), Equal(order, D(9))), octagons);
        var feasible = And(Le(D(3), length), Attachment(graph, labeling, length));
        var lower = All("L", F.Id("Nat"), Implies(feasible, And(Le(D(7), order), Le(D(8), length))));
        var labeledBase = Implies(oriented, Implies(ddm, And(attainment, lower)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", graphType, All("g", labelType, labeledBase))));
        var eight = Call("Fin", D(8));
        var oneBase = Some("G", Call("Digraph", eight), Some("g", new Formula.TypeArrow(eight, F.Id("Int")),
            And(oriented, And(ddm, octagons))));
        return And(allBases, oneBase);
    }

    private static Formula Attachment(Formula graph, Formula labeling, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), D(3), length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), D(3), length);
        var predicate = Apply(Qualified("WeightedSum", "UnshiftedAttachment"), D(7), graph, labeling, cycles, F.Id("h"));
        return Some("h", new Formula.TypeArrow(positions, F.Id("Int")), predicate);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
