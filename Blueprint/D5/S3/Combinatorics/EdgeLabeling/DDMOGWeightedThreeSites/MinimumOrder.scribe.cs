using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class MinimumOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The smallest order of an unshifted weighted ornament with three occupied sites is eleven.",
        H("Minimum order of a three-site weighted ornament"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-three-sites-minimum-order"),
            DeclarationHandle.Create(Module + ".eleven_le_ornament_order"),
            H("Eleven vertices are necessary"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Let n be the order of an arbitrary finite oriented DDM base. The base "
                    + "labels run from 1 through n and the ornament uses the next consecutive labels. "
                    + "The unshifted weighted join uses exactly three distinct base vertices as "
                    + "endpoints of cross arcs. At each occupied site the positive and negative "
                    + "ornament label sums agree. Each occupied site therefore needs at least "
                    + "three distinct positive labels. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5>")),
                Paragraph(Text("With at most ten ornament vertices there must be nine or ten "
                    + "nonzero internal weights. With nine, the three sites each give an additive "
                    + "triple. Across the triples the six distinct summand labels total at least "
                    + "6n + 21, while the three distinct singleton labels total at most 3n + 27. "
                    + "Equality of the sums forces n ≤ 2, whereas three occupied sites force n ≥ 3. "
                    + "The stronger eleven-label classification used in the proof already forces "
                    + "the six summands to be the six smallest labels.")),
                Paragraph(Text("With ten nonzero weights, all ten ornament labels participate. "
                    + "Site balance makes their total even, but the ten consecutive labels sum "
                    + "to 10n + 55, which is odd. Thus the three-site cases of Question 1.11 "
                    + "at orders one through ten have no feasible unshifted weighted ornament. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("The construction in DDMOGWeightedThreeSites.minimum_ten attains "
                    + "order eleven with ten internal arcs on an edgeless base of order three. "
                    + "<https://github.com/the-omega-institute/trureturing/pull/40607>"))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-weighted-three-site-minimum-order"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var integers = F.Id("Int");
        var instances = Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
            OpenBracket, App("Fintype", w), CloseBracket, Sp);
        var baseLabeling = App("IsDDMLabeling", graph, g);
        var attachment = App("UnshiftedAttachment", D(3), graph, g, ornament, h);
        var order = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Fintype")), Dot,
            Operatorname, Grp(F.Id("card"))), [w]);
        var bound = new Formula.Relation(D(1, 1), FormulaRelationOperator.LessThanOrEqual, order);
        var conclusion = new Formula.Logic(baseLabeling, FormulaLogicOperator.Implies,
            new Formula.Logic(attachment, FormulaLogicOperator.Implies, bound));
        var graphsAndLabels = ForAll("G", App("Digraph", v),
            ForAll("g", new Formula.TypeArrow(v, integers),
                ForAll("H", App("Digraph", w),
                    ForAll("h", new Formula.TypeArrow(w, integers), conclusion))));
        return ForAll("V", F.Id("Type"),
            ForAll("W", F.Id("Type"), Seq(instances, graphsAndLabels)));
    }

    private static Formula ForAll(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
