using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites;

internal sealed class DDMOGWeightedTwoSitesMinimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum internal arc count for two occupied attachment sites is eight at every ornament order of at least eight.",
        H("Minimum for two-site weighted ornaments of order at least eight"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-two-sites-minimum-eight"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight"),
            H("The attained eight-arc minimum"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Let the finite base carry its specified DDM labeling. An ornament of order k "
                    + "uses the next k consecutive labels and attaches at exactly two base sites. "
                    + "Weights use incoming minus outgoing neighbor labels. At each occupied site, the "
                    + "positive and negative classes have equal label sums. Zero-weight vertices have no cross arcs. "
                    + "<https://arxiv.org/html/2606.16001v3#S4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5>")),
                Paragraph(Text("An internal arc budget of seven forces seven nonzero-weight vertices. Each has "
                    + "one predecessor and one successor. The positive and negative label-sum equalities and "
                    + "the degree constraints first exclude six active vertices. On the seven active vertices "
                    + "the support is a directed seven-cycle or a disjoint directed triangle and square. Up to "
                    + "one signed scale, the weights have coefficients 2, 2, −2, 1, −1, −1, −1.")),
                Paragraph(Text("In the seven-cycle, step-two label differences telescope to partial sums of "
                    + "the normalized weights. These seven sums include a repetition. Equivalently, the "
                    + "closed integer walk has total positive increment five, so it visits at most six distinct "
                    + "integers. In the triangle and square, the triangle coefficients sum to zero and the "
                    + "opposite square coefficients cancel. The triangle contains one coefficient 2. The "
                    + "other coefficient 2 is opposite −2 in the square. Their label difference has "
                    + "magnitude equal to the smaller site magnitude, and the balance at the larger site "
                    + "forces that difference to equal the triangle label of coefficient 2. Every ornament "
                    + "label exceeds the base order, which is at least the smaller site magnitude.")),
                Paragraph(Text("On the edgeless base labeled 1 and 2, the witness uses the arcs 3→6, 4→10, "
                    + "5→3, 5→6, 6→10, 8→4, 8→5 and 10→8. Its weight vector on labels 3 through 10 is "
                    + "(−1, −2, −1, −2, 0, 1, 0, 2). The equal label sums at sites 1 and 2 are 8 and 10. "
                    + "All labels from 11 through k + 2 are isolated, preserving the weights and arc count."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var baseGraph = F.Id("G");
        var ornament = F.Id("H");
        var order = App("Fintype.card", w);
        var arcs = App("edgeCount", ornament);
        var assumptions = Implies(App("IsDDMLabeling", baseGraph, g),
            Implies(Equal(order, k), Implies(Attachment(baseGraph, g, ornament, h), Le(D(8), arcs))));
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"),
            Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
                OpenBracket, App("Fintype", w), CloseBracket, Sp,
                All("G", App("Digraph", v), All("g", Labeling(v),
                    All("H", App("Digraph", w), All("h", Labeling(w), assumptions)))))));
        var two = App("Fin", D(2));
        var finK = App("Fin", k);
        var edgeless = App("edgeless", two);
        var upper = Some("g", Labeling(two), Some("H", App("Digraph", finK),
            Some("h", Labeling(finK), And(App("IsDDMLabeling", edgeless, g),
                And(Attachment(edgeless, g, ornament, h), Equal(arcs, D(8)))))));
        return All("k", F.Id("Nat"), Implies(Le(D(8), k), And(lower, upper)));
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
