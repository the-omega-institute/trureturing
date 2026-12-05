using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFourNodeThreeCyclesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three directed cycles have attained minimum common length five with four attachment nodes.",
        H("Minimum length for three-cycle four-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-node-three-cycles-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum"),
            H("Three directed cycles with four attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the p = 3, s = 4 case of Question 1.10 in arXiv:2611.10196v1. "
                    + "Take a finite oriented base G of order n with its specified consecutive DDM labeling g. "
                    + "The ornament consists of three vertex-disjoint directed cycles of a common length L at least three, "
                    + "disjoint from the base. Its labeling h bijects the cycle vertices with the integers n+1 through n+3L. "
                    + "The unshifted weighted sum retains the internal arcs and labels of both parts. "
                    + "The joined graph must be oriented, the combined labeling must be DDM, and exactly four "
                    + "base vertices must be incident to the ornament. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("An internal cycle weight is the predecessor label minus the successor label. "
                    + "A positive weight sends an arc to the base vertex labeled by its magnitude. A negative "
                    + "weight receives an arc from that vertex. These weights are nonzero because predecessor "
                    + "and successor are distinct and h is injective. The realized magnitudes lie in the base "
                    + "label interval from 1 to n, so four attachment nodes require n at least four. "
                    + "At each magnitude the two signed label sums agree, and distinct positive labels force "
                    + "at least three vertices in the class. Three triangles supply only nine vertices.")),
                Paragraph(Text("Three quadrilaterals supply twelve vertices, so each of the four classes "
                    + "would have three vertices. The twelve-vertex obstruction in DDMOGFourNodeOrnaments "
                    + "applies to any such balanced partition of the consecutive labels. The four singleton-side "
                    + "labels would have to sum to 6n+39. Each is at most n+12, forcing n at most four. "
                    + "At n = 4 their distinctness bounds their sum by 61, below the required 63.")),
                Paragraph(Text("At order four, add 4 to the cyclic offset rows (1,2,5,4,3), "
                    + "(6,13,7,10,9), and (8,14,11,12,15). They use every offset from 1 to 15 once. "
                    + "The support is exactly {1,2,3,4}, and the actual label sums on each sign "
                    + "are 17, 23, 18, and 32 at the respective magnitudes. The weighted sum therefore "
                    + "attaches the pentagons to every oriented DDM base with its specified labeling at order four. "
                    + "The edgeless base with labels 1 through 4 supplies an attaining base.")),
                Paragraph(Text("The two-cycle four-attachment minimum is eight. Corollary 2.9 of the "
                    + "preprint gives minimum length four for four cycles and four attachment nodes. "
                    + "<https://github.com/the-omega-institute/trureturing/pull/40118> "
                    + "<https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9>"))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-four-node-three-cycles"),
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
        var pentagons = Attachment(graph, labeling, D(5));
        var attainment = Implies(Equal(order, D(4)), pentagons);
        var feasible = And(Le(D(3), length), Attachment(graph, labeling, length));
        var lower = All("L", F.Id("Nat"), Implies(feasible, And(Le(D(4), order), Le(D(5), length))));
        var labeledBase = Implies(oriented, Implies(ddm, And(attainment, lower)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", graphType, All("g", labelType, labeledBase))));
        var four = Call("Fin", D(4));
        var oneBase = Some("G", Call("Digraph", four), Some("g", new Formula.TypeArrow(four, F.Id("Int")),
            And(oriented, And(ddm, pentagons))));
        return And(allBases, oneBase);
    }

    private static Formula Attachment(Formula graph, Formula labeling, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), D(3), length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), D(3), length);
        var predicate = Apply(Qualified("WeightedSum", "UnshiftedAttachment"), D(4), graph, labeling, cycles, F.Id("h"));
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
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
