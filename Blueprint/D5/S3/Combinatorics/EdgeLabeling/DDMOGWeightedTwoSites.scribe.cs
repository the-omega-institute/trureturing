using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGWeightedTwoSitesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two attachment sites require seven ornament vertices and nine internal arcs through order seven.",
        H("Minimum for two-site weighted ornaments through order seven"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-two-sites-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum"),
            H("Infeasibility through order six and an attained nine-arc minimum at order seven"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("This is the two-site case through order seven of the sparsest ornament question in §4. "
                    + "The base is finite with a specified DDM labeling. The attachment requires the join to be "
                    + "oriented, so both induced factors are oriented. The ornament uses "
                    + "each label from n + 1 through n + k once, where n is the base order and k the ornament order. "
                    + "Its internal weight is the incoming neighbor label sum minus the outgoing neighbor label sum. "
                    + "A positive weight sends one arc to its base label, a negative weight receives one arc from "
                    + "its magnitude, and zero gives no cross arc. Exactly two distinct base labels meet a cross arc. "
                    + "Isolated ornament vertices are allowed. <https://arxiv.org/html/2606.16001v3#S4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4>")),
                Paragraph(Text("At either active site the positive and negative classes have equal label sums. "
                    + "The labels are distinct and positive, so each site uses at least three labels. The "
                    + "two sites have disjoint classes. At order six both classes would be triples with even total "
                    + "label sums, but the sum of the six consecutive labels is 6n + 21. At order seven there is "
                    + "a triple in which two labels sum to the third. Comparing the smallest possible pair with the "
                    + "largest label gives 2n + 3 ≤ n + 7, so the base order lies between two and four.")),
                Paragraph(Text("For base orders two, three and four, the ordered pairs of disjoint "
                    + "balanced sign patterns number 24, zero and eight, respectively. At order four either "
                    + "pattern may use either of the two chosen base labels. For each pair of labels and compatible "
                    + "patterns, the kernel checks the orientation search with a budget of eight internal arcs. "
                    + "The search fixes one signed choice per unordered pair, removes the first remaining vertex "
                    + "once its weight equation holds, and updates each remaining target weight. Its completeness "
                    + "proof reads these signed choices from the graph. The degree sum counts each internal arc twice.")),
                Paragraph(Text("Here edgeless(Fin 2) denotes the graph on Fin 2 with empty adjacency. "
                    + "On this base labeled 1 and 2, the nine internal arcs in high-label "
                    + "coordinates are 3→9, 4→9, 5→6, 5→8, 6→7, 7→5, 8→3, 8→4 and 9→5. "
                    + "Their weights in increasing label order are (−1, −1, 2, −2, 1, −2, 2). "
                    + "The equal label sums at sites 1 and 2 are 7 and 14, respectively."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var baseGraph = F.Id("G");
        var ornament = F.Id("H");
        var order = App("Fintype.card", w);
        var arcs = App("edgeCount", ornament);
        var assumptions = Implies(App("IsDDMLabeling", baseGraph, g),
            Implies(Le(order, D(7)), Implies(Attachment(baseGraph, g, ornament, h),
                And(Equal(order, D(7)), Le(D(9), arcs)))));
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"),
            Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
                OpenBracket, App("Fintype", w), CloseBracket, Sp,
                All("G", App("Digraph", v), All("g", Labeling(v),
                    All("H", App("Digraph", w), All("h", Labeling(w), assumptions)))))));
        var two = App("Fin", D(2));
        var seven = App("Fin", D(7));
        var edgeless = App("edgeless", two);
        var upper = Some("g", Labeling(two), Some("H", App("Digraph", seven),
            Some("h", Labeling(seven), And(App("IsDDMLabeling", edgeless, g),
                And(Attachment(edgeless, g, ornament, h), Equal(arcs, D(9)))))));
        return And(lower, upper);
    }

    private static Formula Labeling(Formula vertices) => new Formula.TypeArrow(vertices, F.Id("Int"));
    private static Formula Attachment(Formula graph, Formula g, Formula ornament, Formula h) =>
        App("WeightedSum.UnshiftedAttachment", D(2), graph, g, ornament, h);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(Name(name), [.. args]);
    private static Formula Name(string name)
    {
        var components = name.Split('.');
        var first = Seq(Operatorname, Grp(F.Id(components[0])));
        return components.Length == 1 ? first : Seq(first, Dot, Operatorname, Grp(F.Id(components[1])));
    }
}
