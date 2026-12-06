using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class DDMOGWeightedThreeSitesScaledDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every site of an original unshifted weighted ornament requires at least three internal arcs. "
        + "Dilated disjoint cycles attain this bound at positive multiples of three sites. "
        + "The Lean weighted-join relation also has an edgeless zero-site boundary case.",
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
                Paragraph(Text("For r at least 1, put A = 15r - 14 and B = 16r - 15. "
                    + "For each integer d from A through B, multiply the labels of the directed "
                    + "cycles (4, 5, 7) and (8, 15, 9, 13, 11, 16) by d. Their weights scale by d as "
                    + "well. The equalities 7 + 8 = 15, 4 + 9 = 13, and 5 + 11 = 16 give balance "
                    + "at the three magnitudes d, 2d, and 3d.")),
                Paragraph(Text("For positive coefficients at most 16, the product intervals for distinct "
                    + "coefficients are disjoint because 16A = 15B + 1. This separates both the "
                    + "active labels and the site magnitudes. The site magnitudes are at most 3B, "
                    + "and the active labels lie between 4A and 16B. For any edgeless base of order n "
                    + "with 3B ≤ n < 4A and n + k ≥ 16B, place one isolate at each unused label "
                    + "in the ornament interval from n + 1 to n + k. The r copies contribute 9r "
                    + "internal arcs at exactly 3r sites.")),
                Paragraph(Text("The choice n = 3B recovers the witness for k ≥ 13B. The choice "
                    + "n = 4A - 1 meets the site bound because (4A - 1) - 3B = 12(r - 1). "
                    + "It gives the exact minimum 9r for every k ≥ 16B - (4A - 1) = 196r - 183. "
                    + "This sufficient order is lower than 13B by 12(r - 1).")),
                Paragraph(Text("The r = 0 clause is the edgeless boundary case of Lean's "
                    + "WeightedSum.UnshiftedAttachment relation, outside Question 1.11, which requires "
                    + "positive site count and ornament order. Consecutively label the edgeless base "
                    + "and ornament at any orders n and k. All internal weights vanish, so there are "
                    + "no occupied sites, cross arcs, or internal arcs."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-scaled-site-counts"),
                ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("ornament-core-labels"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel"),
                H("Labels of the nine active vertices"),
                StatementSource.FromAuthor(Disp(CoreTable("coreLabel",
                    D(4), D(5), D(7), D(8), D(1, 5), D(9), D(1, 3), D(1, 1), D(1, 6)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In cycle order, each active offset is labeled by CoreData.label for base order three."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ornament-core-successor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreNext"),
                H("Successor permutation on active vertices"),
                StatementSource.FromAuthor(Disp(CoreTable("coreNext",
                    D(1), D(2), D(0), D(4), D(5), D(6), D(7), D(8), D(3)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The permutation follows the directed triangle and hexagon in the active index order. "
                    + "Its inverse follows the same cycles in reverse."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ornament-core-label-bounds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel_bounds"),
                H("Bounds on active labels"),
                StatementSource.FromAuthor(Disp(CoreBounds())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each active label lies in the inclusive integer interval from four to sixteen."))),
                DescribeRole.Theorem))));

    private static Formula CoreTable(string name, params Formula[] entries)
    {
        var x = F.Id("x");
        var table = new List<Formula> { OpenBracket };
        for (var i = 0; i < entries.Length; i++)
        {
            if (i > 0) table.AddRange([Comma, Sp]);
            table.Add(entries[i]);
        }
        table.Add(CloseBracket);
        return All("x", App("Fin", D(9)), Equal(App(name, x), new Formula.Apply(Seq([.. table]), [x])));
    }

    private static Formula CoreBounds()
    {
        var label = App("coreLabel", F.Id("x"));
        return All("x", App("Fin", D(9)), And(Le(D(4), label), Le(label, D(1, 6))));
    }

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
        var n = F.Id("n");
        var a = Parenthesized(Seq(Product(D(1, 5), r), Sp, Minus, Sp, D(1, 4)));
        var b = Parenthesized(Seq(Product(D(1, 6), r), Sp, Minus, Sp, D(1, 5)));
        var baseVertices = App("Fin", n);
        var i = F.Id("i");
        var baseGraph = App("edgeless", baseVertices);
        var baseLabel = Parenthesized(Seq(Parenthesized(Seq(i, Colon, Sp, baseVertices)),
            Sp, Mapsto, Sp, App("Int.ofNat", App("Fin.val", i)), Sp, Plus, Sp, D(1)));
        var upperConclusion = And(Equal(App("Fintype.card", w, F.Id("f")), k),
            And(Attachment(Product(D(3), r), baseGraph, baseLabel, ornament, h),
                Equal(arcs, Product(D(9), r))));
        var witnesses = Some("W", F.Id("Type"), Some("f", App("Fintype", w),
            Some("H", App("Digraph", w), Some("h", Labeling(w), upperConclusion))));
        var activeAboveBase = new Formula.Relation(n, FormulaRelationOperator.LessThan, Product(D(4), a));
        var lastActiveLabelFits = Le(Product(D(1, 6), b), Seq(n, Sp, Plus, Sp, k));
        var upperPremises = Implies(Le(D(1), r), Implies(Le(Product(D(3), b), n),
            Implies(activeAboveBase, Implies(lastActiveLabelFits, witnesses))));
        var upper = All("r", F.Id("Nat"), All("n", F.Id("Nat"), All("k", F.Id("Nat"), upperPremises)));
        var ornamentVertices = App("Fin", k);
        var emptyOrnament = App("edgeless", ornamentVertices);
        var ornamentLabel = Parenthesized(Seq(Parenthesized(Seq(i, Colon, Sp, ornamentVertices)),
            Sp, Mapsto, Sp, App("Int.ofNat", App("Fin.val", i)), Sp, Plus, Sp,
            Parenthesized(Seq(App("Int.ofNat", n), Sp, Plus, Sp, D(1)))));
        var zero = All("n", F.Id("Nat"), All("k", F.Id("Nat"),
            And(Attachment(D(0), baseGraph, baseLabel, emptyOrnament, ornamentLabel),
                Equal(App("edgeCount", emptyOrnament), D(0)))));
        return And(lower, And(upper, zero));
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
