using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites;

internal sealed class DDMOGWeightedFiveSitesSmallOrdersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original five-site ornaments first exist at order sixteen and require seventeen "
            + "internal arcs at each of orders sixteen and seventeen.",
        H("Five-site ornaments through order seventeen"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-site-small-orders"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrders"
                + ".five_sites_small_order_profile"),
            H("Impossible orders and sharp internal arc minima"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Question 1.11 asks for the fewest internal arcs at a prescribed "
                    + "ornament order and site count. The lower bound ranges over every finite "
                    + "DDM-labeled base and every original unshifted five-site attachment. With "
                    + "base order n and ornament order k, the ornament labels are n + 1 through "
                    + "n + k. Its five occupied sites are the nonzero absolute internal weights. "
                    + "At each site, the two signs have equal sums of actual ornament labels. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("Five sites force n ≥ 5 and at least fifteen active vertices. "
                    + "With fifteen active vertices the five sites are additive triples. The ten "
                    + "summand labels total at least 10n + 55, and the five singleton labels "
                    + "total at most 5(n + k) − 10. Equality requires k ≥ n + 13, ruling out "
                    + "fifteen active vertices throughout the stated range.")),
                Paragraph(Text("Each active vertex requires an incoming and an outgoing internal "
                    + "arc, since every internal neighbor label exceeds n. A budget of sixteen arcs "
                    + "therefore gives exactly sixteen active vertices and a successor permutation "
                    + "on them. The sites consist of four triples and a quartet. A three-against-one "
                    + "quartet would give eleven distinct labels whose sum is at least 11n + 66 "
                    + "equal to five labels whose sum is at most 5(n + k) − 10. Thus the quartet "
                    + "splits two against two, with equal sums on the outer and inner pairs of "
                    + "its four sorted labels. The four triples require 2n + 21 ≤ 2k.")),
                Paragraph(Text("The packing check uses the label interval through n + 17 for "
                    + "both orders. The four-triple bound leaves n equal to five or six. The "
                    + "kernel verifies the complete lists of 93 and 18 packings, respectively. "
                    + "For each packing it tries every distinct signed triple assignment summing "
                    + "to zero and both quartet signs at each remaining magnitude. The signed "
                    + "sum constraint follows from the permutation weight sum and the balanced "
                    + "two-against-two quartet. In a successor permutation each active label "
                    + "has an initial successor from which the recurrence can run for 32 steps "
                    + "on active labels. The next label is the predecessor label minus the "
                    + "current weight, and each step avoids loops and immediate reversals. "
                    + "For every signed row the check finds an active label with no such successor.")),
                Paragraph(Text("An order-sixteen example uses the edgeless base labeled 1 through 5 "
                    + "and ornament arcs 6→9, 7→10, 7→11, 8→9, 9→19, 10→6, 11→12, 12→13, "
                    + "13→8, 14→18, 15→14, 16→21, 17→15, 18→17, 19→7, 20→16, and 21→20. "
                    + "Appending the isolated label 22 attains the same bound at order seventeen. "
                    + "The minimum is sixteen at orders eighteen through twenty and fifteen "
                    + "at every larger order. [Profile from order eighteen](OrderProfile.md)"))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var v = F.Id("V");
        var w = F.Id("W");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var g = F.Id("g");
        var h = F.Id("h");
        var count = Call("edgeCount", ornament);
        var order = new Formula.Apply(QualifiedName("Fintype", "card"), [w]);
        var lowerBound = Seq(Call("IsDDMLabeling", graph, g), Sp, Implies, Sp,
            Attachment(graph, g, ornament, h), Sp, Implies, Sp, order, Sp, Le, Sp, D(1, 7),
            Sp, Implies, Sp, D(1, 6), Sp, Le, Sp, order, Sp, Land, Sp, D(1, 7), Sp, Le, Sp, count);
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            OpenBracket, Call("Fintype", w), CloseBracket, Sp,
            All("G", Call("Digraph", v), All("g", new Formula.TypeArrow(v, F.Id("Int")),
                All("H", Call("Digraph", w), All("h", new Formula.TypeArrow(w, F.Id("Int")),
                    lowerBound)))))));

        var k = F.Id("k");
        var baseVertices = Call("Fin", D(5));
        var edgeless = Call("edgeless", baseVertices);
        var baseLabel = OffsetLabel(baseVertices, D(1));
        var vertices = Call("Fin", k);
        var attains = Seq(Call("IsDDMLabeling", edgeless, baseLabel), Sp, Land, Sp,
            Attachment(edgeless, baseLabel, ornament, OffsetLabel(vertices, D(6))), Sp, Land, Sp,
            count, Sp, Eq, Sp, D(1, 7));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("H"),
            Call("Digraph", vertices), attains);
        var upper = All("k", F.Id("Nat"), Seq(D(1, 6), Sp, Le, Sp, k, Sp, Implies, Sp,
            k, Sp, Le, Sp, D(1, 7), Sp, Implies, Sp, exists));
        return Seq(Open, lower, Close, Sp, Land, Sp, Open, upper, Close);
    }

    private static Formula OffsetLabel(Formula vertices, Formula offset)
    {
        var i = F.Id("i");
        return Seq(Open, Open, i, Colon, Sp, vertices, Close, Sp, Mapsto, Sp,
            new Formula.Apply(QualifiedName("Int", "ofNat"),
                [new Formula.Apply(QualifiedName("Fin", "val"), [i])]), Sp, Plus, Sp, offset, Close);
    }

    private static Formula QualifiedName(string owner, string member) =>
        Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(member)));

    private static Formula Attachment(Formula graph, Formula g, Formula ornament, Formula h) =>
        Call("UnshiftedAttachment", D(5), graph, g, ornament, h);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
