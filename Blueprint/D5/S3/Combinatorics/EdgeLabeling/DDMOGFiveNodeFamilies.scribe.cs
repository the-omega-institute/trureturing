using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGFiveNodeFamiliesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum common length for at least six directed cycles with five attachment nodes is three or four.",
        H("Minimum lengths for five-node cycle ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-node-families"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six"),
            H("Minimum lengths for six or more directed cycles"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Take the five-attachment case of Question 1.10 with p at least six. "
                    + "FiveNodeLengths(p) ranges over all finite oriented DDM bases G with a specified "
                    + "consecutive DDM labeling g. For a base of order n, label the p disjoint directed "
                    + "cycles of common length L at least three bijectively by n+1 through n+pL. "
                    + "The unshifted weighted sum must retain the labelings and original arcs, be oriented "
                    + "and DDM, and have exactly five distinct base vertices incident to cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("A cycle vertex has internal weight equal to its predecessor label minus its "
                    + "successor label. Its magnitude gives the label of the base vertex to which it attaches, "
                    + "and its sign determines the direction of the cross arc. At each magnitude the labels "
                    + "in the two sign classes must have equal sums. Hence the total of all cycle labels "
                    + "is even. For triangles with p congruent to two modulo four there are 3p labels, "
                    + "whose total is odd at every base order.")),
                Paragraph(Text("The five-square seed and the eight-triangle seed each use magnitudes "
                    + "1 through 5 and have equal counts and equal offset sums in the two sign classes "
                    + "at each magnitude. A uniform label shift preserves these equalities, so both seeds "
                    + "balance at every base order at least five. The seven- and nine-triangle seeds "
                    + "use the same five magnitudes and balance at orders seven and six, respectively.")),
                Paragraph(Text("Append consecutive translated copies of a balanced single square using "
                    + "magnitude 1 to reach every square count of at least five. For triangles, append a "
                    + "balanced block of four triangles using magnitudes 1, 2 and 3. Both appended blocks "
                    + "have equal sign counts and offset sums at each of their magnitudes, so they balance "
                    + "at their translated positions. Their supports lie within the seed support. "
                    + "The triangle seeds therefore extend to every p at least six in their respective "
                    + "residue classes, preserving the same five attachments.")),
                Paragraph(Text("At every stated attaining order the same cycle rows work on every oriented "
                    + "DDM base with its given labeling. In particular, take an edgeless base labeled from "
                    + "one through its order. Order five suffices for residues zero and two, order seven "
                    + "for residue three, and order six for residue one."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-five-node-six-or-more"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var labeling = F.Id("g");
        var order = Apply(Qualified("Fintype", "card"), vertices);
        var residue = Call("mod", p, D(4));
        var twice = Eq(residue, D(2));
        var length = Call("ite", twice, D(4), D(3));
        var least = Call("IsLeast", Call("FiveNodeLengths", p), length);
        var evenResidue = new Formula.Logic(Eq(residue, D(0)), FormulaLogicOperator.Or, twice);
        var allowedOrder = Call("ite", evenResidue, Le(D(5), order),
            Eq(order, Call("ite", Eq(residue, D(3)), D(7), D(6))));
        var oriented = Apply(Qualified("Std", "Asymm"), Apply(Qualified("Digraph", "Adj"), graph));
        var positions = Apply(Qualified("WeightedSum", "Positions"), p, length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), p, length);
        var attachment = Apply(Qualified("WeightedSum", "UnshiftedAttachment"),
            D(5), graph, labeling, cycles, F.Id("h"));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("h"),
            new Formula.TypeArrow(positions, F.Id("Int")), attachment);
        var baseLaw = Implies(oriented, Implies(Call("IsDDMLabeling", graph, labeling),
            Implies(allowedOrder, exists)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, Call("Fintype", vertices), CloseBracket, Sp,
            All("G", Call("Digraph", vertices),
                All("g", new Formula.TypeArrow(vertices, F.Id("Int")), baseLaw))));
        return All("p", F.Id("Nat"), Implies(Le(D(6), p),
            new Formula.Logic(least, FormulaLogicOperator.And, allBases)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
