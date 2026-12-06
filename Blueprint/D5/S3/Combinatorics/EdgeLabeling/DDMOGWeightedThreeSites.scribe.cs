using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGWeightedThreeSitesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eleven-vertex ornament attached at three sites needs ten internal arcs, and ten suffice.",
        H("Minimum arc count for eleven-vertex three-site ornaments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-weighted-three-sites-lower-bound"),
                DeclarationHandle.Create(Module + ".edgeCount_ge_ten"),
                H("Lower bound for arbitrary finite bases and ornaments"),
                StatementSource.FromAuthor(Disp(OverAttachments(
                    assumptions => Implies(assumptions, Le(D(1, 0), ArcCount())),
                    FormulaQuantifier.ForAll))),
                Provenance(),
                Blocks(
                    Paragraph(Text("The base carries a consecutive difference distance magic labeling. "
                        + "The ornament uses every label from n + 1 through n + 11, where n is the base "
                        + "order. Each nonzero internal weight gives one cross arc at the base label "
                        + "of its magnitude. Positive weights send arcs to the base and negative "
                        + "weights receive arcs from it. The unshifted join is oriented and uses "
                        + "exactly three distinct base vertices as endpoints of cross arcs. "
                        + "<https://arxiv.org/html/2606.16001v3#S4> "
                        + "<https://arxiv.org/html/2611.10196v1>")),
                    Paragraph(Text("At every occupied site, the positive and negative ornament label "
                        + "sums agree. The labels are positive and distinct, so each site uses at least "
                        + "three vertices. A nonzero-weight vertex needs both an incoming and an outgoing "
                        + "arc. With only one direction present, the weight magnitude would exceed "
                        + "the base order. With at most nine arcs, there are exactly nine nonzero-weight "
                        + "vertices, each with one incoming and one outgoing arc. All other vertices "
                        + "are isolated.")),
                    Paragraph(Text("The active vertices split into three balanced triples. In each "
                        + "triple the two smaller labels sum to the largest. The six smallest available "
                        + "labels have sum 6n + 21 and the three largest have sum 3n + 30. Balance "
                        + "forces n ≤ 3, and three occupied sites force n ≥ 3. Equality forces active "
                        + "labels 4 through 9 and 12 through 14. The label-preserving reindexing "
                        + "transports the attachment to a successor permutation on these labels, "
                        + "with labels 10 and 11 isolated. The complete finite search excludes it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-weighted-three-sites-minimum"),
                DeclarationHandle.Create(Module + ".minimum_ten"),
                H("Attained minimum over all internal arc counts"),
                StatementSource.FromAuthor(Disp(App("IsLeast", Counts(), D(1, 0)))),
                Provenance(),
                Blocks(Paragraph(Text("The feasible set ranges over all finite consecutively DDM-labeled "
                    + "bases and all eleven-vertex ornaments that attach at three sites by the unshifted "
                    + "weighted join. The ten-arc attachment on the edgeless base labeled 1, 2 and 3 "
                    + "puts ten in this set. The arbitrary-graph lower bound proves it is least."))),
                DescribeRole.Theorem))));

    private static AssessedProvenance Provenance() => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality"));

    private static Formula Counts()
    {
        var m = F.Id("m");
        var membership = OverAttachments(assumptions => And(assumptions, EqTo(ArcCount(), m)),
            FormulaQuantifier.Exists);
        return Seq(OpenBrace, m, Sp, Colon, Sp, F.Id("Nat"), Sp, Mid, Sp, membership, CloseBrace);
    }

    private static Formula OverAttachments(
        System.Func<Formula, Formula> body, FormulaQuantifier quantifier)
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var assumptions = And(App("IsDDMLabeling", graph, g),
            And(EqTo(Seq(Operatorname, Grp(F.Id("Fintype")), Dot, App("card", w)), D(1, 1)),
                App("UnshiftedAttachment", D(3), graph, g, ornament, h)));
        var data = Bind(quantifier, "G", App("Digraph", v),
            Bind(quantifier, "g", new Formula.TypeArrow(v, F.Id("Int")),
                Bind(quantifier, "H", App("Digraph", w),
                    Bind(quantifier, "h", new Formula.TypeArrow(w, F.Id("Int")), body(assumptions)))));
        Formula instances = quantifier == FormulaQuantifier.ForAll
            ? Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
                OpenBracket, App("Fintype", w), CloseBracket, Sp, data)
            : Seq(Exists, Sp, App("Fintype", v), Sp, Comma, Sp,
                Exists, Sp, App("Fintype", w), Sp, Comma, Sp, data);
        return Bind(quantifier, "V", F.Id("Type"), Bind(quantifier, "W", F.Id("Type"), instances));
    }

    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), type, body);
    private static Formula ArcCount() => App("edgeCount", F.Id("H"));
    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
