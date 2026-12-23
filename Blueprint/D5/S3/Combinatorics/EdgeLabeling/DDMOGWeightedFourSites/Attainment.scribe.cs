using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites;

internal sealed class DDMOGWeightedFourSitesAttainmentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum internal arc count of a four-site ornament is thirteen at every order at least thirty.",
        H("Eventual minimum for four-site weighted ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-site-eventual-minimum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/Attainment"
                + ".four_sites_eventual_minimum"),
            H("Attainment of thirteen internal arcs"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("In Definition 1.5 the finite oriented base retains its consecutive DDM "
                    + "labels from 1 through n, and the ornament uses every label from n + 1 through n + k. "
                    + "A positive internal weight directs an arc to the base label of that magnitude, "
                    + "and a negative weight directs an arc from that base label. The count in "
                    + "Question 1.11 concerns arcs internal to the ornament. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("Use the edgeless base with labels 1 through 6. Doubling the labels of "
                    + "the three-site triangle and hexagon doubles their predecessor-minus-successor "
                    + "weights. This gives the cycles (8, 10, 14) and (16, 30, 18, 26, 22, 32), with "
                    + "weights (4, −6, 2) and (2, −2, 4, −4, −6, 6) in cyclic order. Add the directed "
                    + "square (33, 35, 34, 36), with weights (1, −1, −1, 1).")),
                Paragraph(Text("The two sign classes balance at each occupied site. At site 1 the "
                    + "balance is 33 + 36 = 35 + 34. At sites 2, 4, and 6 the balances are "
                    + "14 + 16 = 30, 8 + 18 = 26, and 32 = 10 + 22, respectively. "
                    + "Every other label in the interval from 7 through 6 + k belongs to an isolated vertex. "
                    + "The last active label is 36, so the same thirteen arcs give an attachment at "
                    + "every order k ≥ 30.")),
                Paragraph(Text("The universal bound in four_sites_thirteen_le applies to every finite "
                    + "consecutively DDM-labeled base and every original unshifted four-site attachment. "
                    + "The construction attains that bound on the fixed six-vertex base."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var count = Call("edgeCount", ornament);
        var thirteen = D(1, 3);
        var lowerBound = Seq(Call("IsDDMLabeling", graph, g), Sp, Implies, Sp,
            Attachment(graph, g, ornament, h), Sp, Implies, Sp, thirteen, Sp, Le, Sp, count);
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            OpenBracket, Call("Fintype", w), CloseBracket, Sp,
            All("G", Call("Digraph", v), All("g", new Formula.TypeArrow(v, F.Id("Int")),
                All("H", Call("Digraph", w), All("h", new Formula.TypeArrow(w, F.Id("Int")),
                    lowerBound)))))));
        var k = F.Id("k");
        var baseVertices = Call("Fin", D(6));
        var edgeless = Call("edgeless", baseVertices);
        var baseLabel = OffsetLabel(baseVertices, 1);
        var vertices = Call("Fin", k);
        var attains = Seq(Call("IsDDMLabeling", edgeless, baseLabel), Sp, Land, Sp,
            Attachment(edgeless, baseLabel, ornament, OffsetLabel(vertices, 7)), Sp, Land, Sp,
            new Formula.Relation(count, FormulaRelationOperator.Equal, thirteen));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("H"),
            Call("Digraph", vertices), attains);
        var upper = All("k", F.Id("Nat"), Seq(D(3, 0), Sp, Le, Sp, k, Sp, Implies, Sp, exists));
        return Seq(Open, lower, Close, Sp, Land, Sp, Open, upper, Close);
    }

    private static Formula OffsetLabel(Formula vertices, byte offset)
    {
        var i = F.Id("i");
        return Seq(Open, Open, i, Colon, Sp, vertices, Close, Sp, Mapsto, Sp,
            Cast(i), Sp, Plus, Sp, D(offset), Close);
    }

    private static Formula Cast(Formula i) =>
        new Formula.Apply(QualifiedName("Int", "ofNat"),
            [new Formula.Apply(QualifiedName("Fin", "val"), [i])]);

    private static Formula QualifiedName(string owner, string member) =>
        Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(member)));

    private static Formula Attachment(Formula graph, Formula g, Formula ornament, Formula h) =>
        Call("UnshiftedAttachment", D(4), graph, g, ornament, h);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
