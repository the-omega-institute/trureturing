using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites;

internal sealed class DDMOGWeightedFourSitesOrderProfileDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original four-site ornaments first exist at order thirteen and need fourteen internal arcs "
            + "there. At every larger order, the minimum is thirteen.",
        H("Order profile of four-site ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-site-order-profile"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile"
                + ".four_sites_order_profile"),
            H("The exact order profile"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The base is any finite oriented DDM digraph with consecutive labels "
                    + "1 through n. In the original unshifted join the ornament uses the full interval from "
                    + "n + 1 through n + k. Internal weights are incoming neighbor-label sums minus "
                    + "outgoing neighbor-label sums. At each occupied base label the positive and "
                    + "negative classes have equal label sums. The minimized count includes the "
                    + "internal ornament arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("Each occupied site needs at least three active labels. A three-vertex "
                    + "site has two labels whose sum is the third. If all four sites are triples, the "
                    + "smallest possible sum of the eight summands must fit beneath the largest possible "
                    + "sum of the four singleton labels. This gives 2n + 21 ≤ 2k, impossible through "
                    + "order fourteen since n ≥ 4. At order fourteen, if every vertex had nonzero "
                    + "internal weight, their labels would sum to the odd total 14n + 105, whereas "
                    + "each site's label sum is even. Thus through "
                    + "order fourteen any attachment has thirteen active labels in three triples and a "
                    + "quartet. The three-triple sum bound gives n + 8 ≤ k.")),
                Paragraph(Text("At order thirteen the total label sum 13n + 91 must be even. Together "
                    + "with 4 ≤ n ≤ 5 this gives n = 5. The packing bound is tight. The summands are "
                    + "6 through 11, the three singleton labels are 16 through 18, and the quartet "
                    + "balances 12 + 15 against 13 + 14.")),
                Paragraph(Text("Every active vertex has an incoming and an outgoing internal arc. "
                    + "Thirteen arcs would give one of each at every vertex, so the successor map would "
                    + "be a permutation and the sum of its internal weights would be zero. There are two "
                    + "label packings and 192 signed weight profiles after fixing the sign at label 12 "
                    + "by global reversal. For each profile the kernel checks that at least one of "
                    + "labels 18, 17, 8, and 7 has no possible starting arc whose next twelve steps "
                    + "stay in the label interval and avoid loops and immediate backtracking. "
                    + "The recursion subtracts the current weight from the predecessor label to "
                    + "obtain the successor label.")),
                Paragraph(Text("Both minima use the edgeless base labeled 1 through 5. At order "
                    + "thirteen take the arcs 6→10, 7→16, 8→11, 9→10, 10→14, 11→6, 12→15, "
                    + "13→17, 14→13, 15→9, 16→8, 17→18, 18→7, and 18→12. At order fourteen "
                    + "take cycles (6, 9, 7, 12, 10, 8), (11, 14, 13, 16), and (15, 18, 19), "
                    + "with label 17 isolated. Higher orders append isolated vertices with the next "
                    + "consecutive labels. The universal thirteen-arc bound applies at every order."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var w = F.Id("W");
        var v = F.Id("V");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var g = F.Id("g");
        var h = F.Id("h");
        var count = Call("edgeCount", ornament);
        var order = new Formula.Apply(QualifiedName("Fintype", "card"), [w]);
        var lowerBound = Seq(Call("IsDDMLabeling", graph, g), Sp, Implies, Sp,
            Attachment(graph, g, ornament, h), Sp, Implies, Sp,
            D(1, 3), Sp, Le, Sp, order, Sp, Land, Sp, Minimum(order), Sp, Le, Sp, count);
        var lower = All("W", F.Id("Type"), All("V", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", w), CloseBracket, Sp,
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            All("G", Call("Digraph", v), All("g", new Formula.TypeArrow(v, F.Id("Int")),
                All("H", Call("Digraph", w), All("h", new Formula.TypeArrow(w, F.Id("Int")),
                    lowerBound)))))));

        var k = F.Id("k");
        var baseVertices = Call("Fin", D(5));
        var edgeless = Call("edgeless", baseVertices);
        var baseLabel = OffsetLabel(baseVertices, 1);
        var vertices = Call("Fin", k);
        var attains = Seq(Call("IsDDMLabeling", edgeless, baseLabel), Sp, Land, Sp,
            Attachment(edgeless, baseLabel, ornament, OffsetLabel(vertices, 6)), Sp, Land, Sp,
            new Formula.Relation(count, FormulaRelationOperator.Equal, Minimum(k)));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("H"),
            Call("Digraph", vertices), attains);
        var upper = All("k", F.Id("Nat"), Seq(D(1, 3), Sp, Le, Sp, k, Sp, Implies, Sp, exists));
        return Seq(Open, lower, Close, Sp, Land, Sp, Open, upper, Close);
    }

    private static Formula Minimum(Formula order) =>
        Call("ite", new Formula.Relation(order, FormulaRelationOperator.Equal, D(1, 3)),
            D(1, 4), D(1, 3));

    private static Formula OffsetLabel(Formula vertices, byte offset)
    {
        var i = F.Id("i");
        return Seq(Open, Open, i, Colon, Sp, vertices, Close, Sp, Mapsto, Sp,
            new Formula.Apply(QualifiedName("Int", "ofNat"),
                [new Formula.Apply(QualifiedName("Fin", "val"), [i])]), Sp, Plus, Sp, D(offset), Close);
    }

    private static Formula QualifiedName(string owner, string member) =>
        Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(member)));

    private static Formula Attachment(Formula graph, Formula g, Formula ornament, Formula h) =>
        Call("UnshiftedAttachment", D(4), graph, g, ornament, h);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
