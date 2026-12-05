using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFiveNodeFourCyclesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four directed cycles have attained minimum common length five with five attachment nodes.",
        H("Minimum length for four-cycle five-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-node-four-cycles-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum"),
            H("Four directed cycles with five attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the p = 4, s = 5 case of Question 1.10 in arXiv:2611.10196v1. "
                    + "Take a finite oriented base G of order n with its specified consecutive DDM labeling g. "
                    + "The ornament is four vertex-disjoint directed cycles of common length L at least three, "
                    + "disjoint from the base. The cycle labeling h bijects their vertices with the integers "
                    + "n+1 through n+4L. The weighted sum at shift zero retains both original arc sets and both "
                    + "labelings. The joined graph is oriented, the combined labeling is DDM, and exactly five "
                    + "distinct base vertices are incident to cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("Internal cycle weights are predecessor labels minus successor labels. "
                    + "These weights are nonzero because the predecessor and successor have distinct labels. "
                    + "A positive weight sends an arc to the base vertex labeled by its magnitude. "
                    + "A negative weight receives an arc from that vertex. Exactly five magnitudes occur "
                    + "in 1 through n, so n is at least five. The sign sides at each magnitude have equal "
                    + "label sums. Positivity and distinctness force at least three vertices in each class, "
                    + "so four triangles supplying twelve vertices cannot realize five classes.")),
                Paragraph(Text("In a directed square, moving to the opposite position swaps predecessor "
                    + "and successor and reverses the internal weight. This involution matches the positive "
                    + "and negative sides at each magnitude across the four squares. Every balanced class "
                    + "therefore has even size and at least four vertices. Five such classes require at least "
                    + "twenty vertices, while four squares supply sixteen.")),
                Paragraph(Text("For four pentagons, add n to the cyclic offset rows (1,3,2,6,4), "
                    + "(5,10,9,8,14), (7,13,12,11,16), and (15,19,18,20,17). They use 1 through 20 "
                    + "exactly once. At each magnitude from 1 through 5, each sign side contains two "
                    + "vertices and has offset sum 21. Adding n increases both sums by 2n. "
                    + "This labeling works for every labeled oriented DDM base of order at least five.")),
                Paragraph(Text("The edgeless digraph on Fin 5 has consecutive DDM labeling i.val + 1. "
                    + "Using the same offsets with n = 5 gives an attaining attachment on this base."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-five-node-four-cycles"),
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
        var attainment = Implies(Le(D(5), order), Attachment(graph, labeling, D(5)));
        var feasible = And(Le(D(3), length), Attachment(graph, labeling, length));
        var lower = All("L", F.Id("Nat"), Implies(feasible, And(Le(D(5), order), Le(D(5), length))));
        var labeledBase = Implies(Oriented(graph), Implies(Call("IsDDMLabeling", graph, labeling),
            And(attainment, lower)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", graphType, All("g", labelType, labeledBase))));
        var five = Call("Fin", D(5));
        var edgeless = Parenthesized(Seq(Perp, Colon, Sp, Call("Digraph", five)));
        var i = F.Id("i");
        var value = Apply(Qualified("Int", "ofNat"), Apply(Qualified("Fin", "val"), i));
        var consecutive = Parenthesized(Seq(Parenthesized(Seq(i, Colon, Sp, five)),
            Sp, Mapsto, Sp, value, Plus, D(1)));
        var orderFive = And(Oriented(edgeless), And(Call("IsDDMLabeling", edgeless, consecutive),
            Attachment(edgeless, consecutive, D(5))));
        return And(allBases, orderFive);
    }

    private static Formula Oriented(Formula graph) =>
        Apply(Qualified("Std", "Asymm"), Apply(Qualified("Digraph", "Adj"), graph));

    private static Formula Attachment(Formula graph, Formula labeling, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), D(4), length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), D(4), length);
        var predicate = Apply(Qualified("WeightedSum", "UnshiftedAttachment"), D(5), graph, labeling, cycles, F.Id("h"));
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
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
