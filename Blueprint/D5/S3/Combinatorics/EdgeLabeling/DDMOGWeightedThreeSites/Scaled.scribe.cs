using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class DDMOGWeightedThreeSitesScaledDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every site of an original unshifted weighted ornament requires at least three internal arcs. "
        + "At positive multiples of three sites, dilated disjoint cycles attain this bound for all sufficiently large orders.",
        H("Eventual arc minima for site counts divisible by three"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-scaled-site-counts"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts"),
            H("Universal lower bound and attainment by dilation"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("In the original unshifted weighted join, every nonzero internal ornament "
                    + "weight has magnitude equal to an occupied base label. At each occupied site the "
                    + "ornament label sums of the two signs agree. Positivity forces both signs to occur "
                    + "and distinctness rules out one vertex on each side. Thus s occupied sites require "
                    + "at least 3s nonzero-weight vertices. Each has an internal outgoing arc because a "
                    + "nonzero weight from incoming arcs alone would exceed the base order. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("Take B = 16r - 15 and use the edgeless base labeled 1 through 3B. "
                    + "For each integer d from 15r - 14 through B, multiply the labels of the directed "
                    + "cycles (4, 5, 7) and (8, 15, 9, 13, 11, 16) by d. Their weights scale by d as "
                    + "well. The equalities 7 + 8 = 15, 4 + 9 = 13, and 5 + 11 = 16 give balance "
                    + "at the three magnitudes d, 2d, and 3d.")),
                Paragraph(Text("For positive coefficients at most 16, the product intervals for distinct "
                    + "coefficients are disjoint because 16(15r - 14) = 15B + 1. This separates both the "
                    + "active labels and the site magnitudes. The active labels lie between 3B + 1 "
                    + "and 16B. For k at least 13B, give each remaining label through 3B + k an isolated "
                    + "vertex. The high labels are then consecutive, the 3r sites balance, and the r "
                    + "copies contribute exactly 9r internal arcs."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-scaled-site-counts"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var s = F.Id("s");
        var r = F.Id("r");
        var k = F.Id("k");
        var g = F.Id("g");
        var h = F.Id("h");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var arcs = App("edgeCount", ornament);
        var lowerConclusion = Implies(App("IsDDMLabeling", graph, g),
            Implies(Attachment(s, graph, g, ornament, h), Le(Product(D(3), s), arcs)));
        var lowerParameters = All("s", F.Id("Nat"), All("G", App("Digraph", v), All("g", Labeling(v),
            All("H", App("Digraph", w), All("h", Labeling(w), lowerConclusion)))));
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"),
            Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
                OpenBracket, App("Fintype", w), CloseBracket, Sp, lowerParameters)));
        var b = Parenthesized(Seq(Product(D(1, 6), r), Sp, Minus, Sp, D(1, 5)));
        var baseVertices = App("Fin", Product(D(3), b));
        var i = F.Id("i");
        var baseLabel = Parenthesized(Seq(Parenthesized(Seq(i, Colon, Sp, baseVertices)),
            Sp, Mapsto, Sp, App("Int.ofNat", App("Fin.val", i)), Sp, Plus, Sp, D(1)));
        var upperConclusion = And(Equal(App("Fintype.card", w), k),
            And(Attachment(Product(D(3), r), App("edgeless", baseVertices), baseLabel, ornament, h),
                Equal(arcs, Product(D(9), r))));
        var witnesses = Some("W", F.Id("Type"), Some("f", App("Fintype", w),
            Some("H", App("Digraph", w), Some("h", Labeling(w), upperConclusion))));
        var upper = All("r", F.Id("Nat"), All("k", F.Id("Nat"),
            Implies(Le(D(1), r), Implies(Le(Product(D(1, 3), b), k), witnesses))));
        return And(lower, upper);
    }

    private static Formula Parenthesized(Formula f) => Seq(Open, f, Close);
    private static Formula Product(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Labeling(Formula vertices) => new Formula.TypeArrow(vertices, F.Id("Int"));
    private static Formula Attachment(Formula s, Formula graph, Formula g, Formula ornament, Formula h) =>
        App("WeightedSum.UnshiftedAttachment", s, graph, g, ornament, h);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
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
