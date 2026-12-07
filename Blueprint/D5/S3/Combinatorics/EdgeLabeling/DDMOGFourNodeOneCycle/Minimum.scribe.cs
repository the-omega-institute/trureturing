using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle;

internal sealed class MinimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single directed cycle has attained minimum length sixteen with four attachment nodes.",
        H("Minimum length for one-cycle four-node ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-node-one-cycle-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum"),
            H("One directed cycle with four attachment nodes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the p = 1, s = 4 case of Question 1.10 in arXiv:2611.10196v1. "
                    + "Take a finite oriented base G of order n with its specified DDM labeling g by 1 through n. "
                    + "Label a disjoint directed cycle of length L at least three bijectively by n+1 through n+L. "
                    + "The unshifted weighted sum retains both internal arc sets and both labelings. "
                    + "The joined graph is oriented, the combined labeling is DDM, and exactly four "
                    + "distinct base vertices are incident to cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("Internal cycle weights are predecessor labels minus successor labels. "
                    + "They are nonzero by injectivity of the labeling. A positive weight sends an arc to the "
                    + "base vertex labeled by its magnitude, and a negative weight receives an arc from that vertex. "
                    + "The four magnitudes lie in 1 through n, giving n at least four. "
                    + "For each magnitude the positive and negative label sums agree, and distinct labels "
                    + "force at least three vertices in the magnitude class.")),
                Paragraph(Text("The balanced partition excludes lengths through twelve, and the odd total "
                    + "label sum excludes fourteen. At length thirteen the order bound and parity leave only "
                    + "base order five. At length fifteen, balance and the zero sum of internal cycle weights "
                    + "leave only base orders four, six and eight. "
                    + "The finite checker enumerates balanced covers and assignments of distinct signed magnitudes. "
                    + "The trace starts at offset one and tries each possible successor. At each step it "
                    + "subtracts the current vertex's weight from the predecessor offset to obtain the next "
                    + "offset, which must be unused. The check follows consecutive vertices along an open path. "
                    + "The completeness theorem shows that every feasible cyclic labeling passes this necessary "
                    + "check. The length-thirteen and length-fifteen certificates reject "
                    + "all the indicated orders.")),
                Paragraph(Text("At order four, add 4 to the cyclic offsets "
                    + "(1,14,2,15,5,12,4,16,6,13,8,11,7,9,3,10). "
                    + "The realized magnitudes are exactly 1, 2, 3 and 4. "
                    + "Their label sums on each sign side are 31, 37, 19 and 13, respectively. "
                    + "The weighted sum attaches this cycle to every oriented DDM base of order four with "
                    + "its specified labeling. The edgeless base labeled by 1 through 4 gives attainment."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-four-node-one-cycle"),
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
        var attainment = Implies(Equal(order, D(4)), Attachment(graph, labeling, D(1, 6)));
        var feasible = And(Le(D(3), length), Attachment(graph, labeling, length));
        var lower = All("L", F.Id("Nat"), Implies(feasible, And(Le(D(4), order), Le(D(1, 6), length))));
        var labeledBase = Implies(Oriented(graph), Implies(Call("IsDDMLabeling", graph, labeling),
            And(attainment, lower)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", graphType, All("g", labelType, labeledBase))));
        var four = Call("Fin", D(4));
        var edgeless = Parenthesized(Seq(Perp, Colon, Sp, Call("Digraph", four)));
        var i = F.Id("i");
        var value = Apply(Qualified("Int", "ofNat"), Apply(Qualified("Fin", "val"), i));
        var consecutive = Parenthesized(Seq(Parenthesized(Seq(i, Colon, Sp, four)),
            Sp, Mapsto, Sp, value, Plus, D(1)));
        var orderFour = And(Oriented(edgeless), And(Call("IsDDMLabeling", edgeless, consecutive),
            Attachment(edgeless, consecutive, D(1, 6))));
        return And(allBases, orderFour);
    }

    private static Formula Oriented(Formula graph) =>
        Apply(Qualified("Std", "Asymm"), Apply(Qualified("Digraph", "Adj"), graph));

    private static Formula Attachment(Formula graph, Formula labeling, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), D(1), length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), D(1), length);
        var predicate = Apply(Qualified("WeightedSum", "UnshiftedAttachment"), D(4), graph, labeling, cycles, F.Id("h"));
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("h"),
            new Formula.TypeArrow(positions, F.Id("Int")), predicate);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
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
