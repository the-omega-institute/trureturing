using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites;

internal sealed class DDMOGWeightedFiveSitesOrderProfileDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original five-site ornaments have minimum sixteen internal arcs at orders eighteen "
            + "through twenty and fifteen at every larger order.",
        H("Minimum internal arc count for five-site ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-five-site-order-profile"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile"
                + ".five_sites_order_profile"),
            H("Universal bounds and sharp attainment from order eighteen"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The base is a consecutively labeled DDM digraph of order n, "
                    + "and the original unshifted join uses labels n + 1 through n + k on the "
                    + "ornament. The weight at each ornament vertex is the sum of incoming "
                    + "neighbor labels minus the sum of outgoing neighbor labels. The occupied "
                    + "base labels are the nonzero absolute values of these weights. At each "
                    + "site the two opposite sign classes have equal sums of ornament labels. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>")),
                Paragraph(Text("Each occupied site needs at least three distinct labels. "
                    + "Every nonzero-weight vertex has an incoming and an outgoing internal arc, "
                    + "since a single internal neighbor contributes more than n on its side. "
                    + "With fifteen arcs the fifteen active vertices therefore have exactly one "
                    + "incoming and one outgoing arc each. The successor is a permutation and "
                    + "the five sites are triples. Each triple has two labels of weight s whose "
                    + "sum is the third label, of weight −s.")),
                Paragraph(Text("The total weight of the permutation is zero, so the five signed "
                    + "majority weights sum to zero. For n = 5 their magnitudes are 1 through 5, "
                    + "which have odd sum. Also, the ten summand labels sum to at least 10n + 55, "
                    + "and the five singleton labels sum to at most 5(n + k) − 10. The two sums "
                    + "are equal, giving k ≥ n + 13. Through order twenty this leaves (n, k) "
                    + "equal to (6, 19), (6, 20), or (7, 20).")),
                Paragraph(Text("The finite check enumerates equal-sum label sets and all "
                    + "pairings that partition them into additive triples. It assigns distinct "
                    + "signed magnitudes with sum zero, determining the final sign and magnitude "
                    + "from the preceding entries. In a successor permutation, every active "
                    + "label must admit an initial successor whose forced trace stays on active "
                    + "labels and avoids loops and immediate reversals. The recurrence subtracts "
                    + "the current weight from the predecessor label. For each candidate, some "
                    + "active label has no trace of twelve steps.")),
                Paragraph(Text("At order eighteen the edgeless base uses labels 1 through 5. "
                    + "Take the internal arcs 6→15, 7→10, 7→14, 8→11, 9→22, 10→12, 11→13, "
                    + "12→6, 13→14, 14→21, 15→8, 19→20, 20→23, 21→9, 22→7, and 23→19. "
                    + "At order twenty-one the edgeless base uses labels 1 through 6. Take "
                    + "the directed cycles (7, 26, 9, 20, 8, 24, 14, 27, 10, 25) and "
                    + "(11, 19, 15, 13, 16). Unlisted ornament labels are isolated. "
                    + "Appending isolated vertices with the next consecutive ornament labels "
                    + "preserves the original attachment and the count."))),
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
            Attachment(graph, g, ornament, h), Sp, Implies, Sp,
            D(1, 5), Sp, Le, Sp, count, Sp, Land, Sp, Open, order, Sp, Le, Sp, D(2, 0),
            Sp, Implies, Sp, D(1, 6), Sp, Le, Sp, count, Close);
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            OpenBracket, Call("Fintype", w), CloseBracket, Sp,
            All("G", Call("Digraph", v), All("g", new Formula.TypeArrow(v, F.Id("Int")),
                All("H", Call("Digraph", w), All("h", new Formula.TypeArrow(w, F.Id("Int")),
                    lowerBound)))))));

        var k = F.Id("k");
        var n = F.Id("n");
        var baseVertices = Call("Fin", n);
        var edgeless = Call("edgeless", baseVertices);
        var baseLabel = OffsetLabel(baseVertices, D(1));
        var vertices = Call("Fin", k);
        var attains = Seq(Call("IsDDMLabeling", edgeless, baseLabel), Sp, Land, Sp,
            Attachment(edgeless, baseLabel, ornament, OffsetLabel(vertices,
                Seq(Open, n, Sp, Plus, Sp, D(1), Close))), Sp, Land, Sp,
            Open, k, Sp, Le, Sp, D(2, 0), Sp, Implies, Sp, count, Sp, Eq, Sp, D(1, 6), Close,
            Sp, Land, Sp, Open, D(2, 1), Sp, Le, Sp, k, Sp, Implies, Sp, count, Sp, Eq, Sp, D(1, 5),
            Close);
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("n"),
            F.Id("Nat"), new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("H"),
                Call("Digraph", vertices), attains));
        var upper = All("k", F.Id("Nat"), Seq(D(1, 8), Sp, Le, Sp, k, Sp, Implies, Sp, exists));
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
