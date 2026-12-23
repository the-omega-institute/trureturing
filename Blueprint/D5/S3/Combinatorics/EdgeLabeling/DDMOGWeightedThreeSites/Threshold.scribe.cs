using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class DDMOGWeightedThreeSitesThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unshifted three-site weighted ornament of order at most twelve needs at least ten internal arcs. The minimum internal arc count of an unshifted three-site weighted ornament is ten at order twelve and nine at every order from thirteen onward.",
        H("Nine-arc threshold for three-site weighted ornaments"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-three-sites-nine-arc-threshold"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold"),
            H("Exact minima at order twelve and from order thirteen"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The finite base is a DDM digraph with its specified consecutive labeling. "
                    + "The unshifted attachment assigns the next consecutive labels to the ornament and "
                    + "has exactly three occupied base sites. Internal weights are incoming minus outgoing "
                    + "neighbor-label sums. The count includes arcs within the ornament. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11> "
                    + "<https://github.com/the-omega-institute/trureturing/issues/40610>")),
                Paragraph(Text("Each nonzero internal weight has magnitude at most the base order. Since "
                    + "every ornament label exceeds that order, a nonzero-weight vertex has both an "
                    + "incoming and an outgoing arc. The balance of the two signs at each occupied site "
                    + "requires at least three vertices at its magnitude. With nine arcs these nine "
                    + "vertices have one predecessor and one successor each, and every other vertex is isolated.")),
                Paragraph(Text("At each magnitude the two same-sign labels sum to the unique opposite-sign "
                    + "label. Through order twelve the six distinct summands have sum at least 6n + 21, and "
                    + "the three distinct singleton labels have sum at most 3n + 33, where n is the base order. "
                    + "Equality of the sums and the three distinct occupied sites restrict n to 3 or 4. "
                    + "The checker lists all disjoint additive triples, applies both signs and all distinct "
                    + "magnitudes, and tests compatible predecessor and successor rows. The kernel replays "
                    + "624 signed assignments for n = 3 and 384 for n = 4.")),
                Paragraph(Text("The frozen order-eleven minimum is ten, proved in "
                    + "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.minimum_ten. "
                    + "Extend its attaining construction by the isolated label 15. Over the edgeless "
                    + "base labeled 1, 2, 3, the ornament arcs are "
                    + "4→5, 4→8, 5→6, 6→8, 7→14, 8→13, 9→12, 12→7, 13→9 and 14→4. "
                    + "Labels 10, 11 and 15 are isolated. The weights on labels 4 through 15 are "
                    + "(1, −2, −3, −2, −3, 1, 0, 0, 2, −1, 3, 0). The equal positive and "
                    + "negative label sums at sites 1, 2 and 3 are respectively 13, 12 and 14. "
                    + "The ten arcs attain the arbitrary-base lower bound at order twelve. "
                    + "<https://github.com/the-omega-institute/trureturing/pull/40607> "
                    + "<https://github.com/the-omega-institute/trureturing/issues/40610#issuecomment-7450983511>")),
                Paragraph(Text("Over the edgeless base labeled 1, 2, 3, direct the cycles in the order "
                    + "4→5→7→4 and 8→15→9→13→11→16→8. On labels 4 through 16 the weights are "
                    + "(2, −3, 0, 1, 1, 2, 0, −3, 0, −2, 0, −1, 3). The positive and negative label sums "
                    + "at the three sites are respectively 15, 13, and 16. Labels 6, 10, 12, and 14 "
                    + "are isolated, as are all labels above 16 in each larger ornament."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ornament-padding"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad"),
                H("Transport of ornament arcs by an embedding"),
                StatementSource.FromAuthor(Disp(PadDefinition())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The embedded vertices carry the original arcs. "
                    + "Vertices outside the image of the embedding are isolated."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ornament-padding-preserves-attachment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad_attachment"),
                H("Consecutive padding preserves attachment and arc count"),
                StatementSource.FromAuthor(Disp(PadAttachment())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The initial-segment embedding preserves each old consecutive label. "
                    + "The larger ornament has the same occupied sites and the same number of internal arcs."))),
                DescribeRole.Theorem))));

    private static Formula PadDefinition()
    {
        var m = F.Id("m");
        var k = F.Id("k");
        var ornament = F.Id("H");
        var embedding = F.Id("e");
        var small = App("Fin", m);
        var large = App("Fin", k);
        var i = F.Id("i");
        var j = F.Id("j");
        var u = F.Id("u");
        var v = F.Id("v");
        var originalArc = App("Digraph.Adj", ornament, i, j);
        var endpoints = And(Equal(new Formula.Apply(embedding, [i]), u),
            Equal(new Formula.Apply(embedding, [j]), v));
        var transportedArc = App("Digraph.Adj", App("pad", ornament, embedding), u, v);
        var criterion = new Formula.Logic(transportedArc, FormulaLogicOperator.Iff,
            Some("i", small, Some("j", small, And(originalArc, endpoints))));
        return All("m", F.Id("Nat"), All("k", F.Id("Nat"),
            All("H", App("Digraph", small), All("e", App("Function.Embedding", small, large),
                All("u", large, All("v", large, criterion))))));
    }

    private static Formula PadAttachment()
    {
        var v = F.Id("V");
        var m = F.Id("m");
        var k = F.Id("k");
        var s = F.Id("s");
        var graph = F.Id("G");
        var g = F.Id("g");
        var ornament = F.Id("H");
        var padded = App("pad", ornament, App("Fin.castLEEmb", F.Id("hk")));
        var label = App("CoreData.label", App("Fintype.card", v));
        Formula Attached(Formula h) => App("WeightedSum.UnshiftedAttachment", s, graph, g, h, label);
        var conclusion = And(Attached(padded), Equal(App("edgeCount", padded), App("edgeCount", ornament)));
        var premises = Implies(App("IsDDMLabeling", graph, g),
            Implies(Attached(ornament), All("hk", Le(m, k), conclusion)));
        var graphParameters = All("G", App("Digraph", v), All("g", Labeling(v),
            All("H", App("Digraph", App("Fin", m)), premises)));
        var sizes = All("s", F.Id("Nat"), All("m", F.Id("Nat"), All("k", F.Id("Nat"), graphParameters)));
        return All("V", F.Id("Type"), Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
            sizes));
    }

    private static Formula Statement()
    {
        var k = F.Id("k");
        var v = F.Id("V");
        var w = F.Id("W");
        var g = F.Id("g");
        var h = F.Id("h");
        var graph = F.Id("G");
        var ornament = F.Id("H");
        var arcs = App("edgeCount", ornament);
        var bounds = And(Le(D(9), arcs), Implies(Le(App("Fintype.card", w), D(1, 2)), Le(D(1, 0), arcs)));
        var assumptions = Implies(App("IsDDMLabeling", graph, g),
            Implies(Attachment(graph, g, ornament, h), bounds));
        var lower = All("V", F.Id("Type"), All("W", F.Id("Type"),
            Seq(OpenBracket, App("Fintype", v), CloseBracket, Sp,
                OpenBracket, App("Fintype", w), CloseBracket, Sp,
                All("G", App("Digraph", v), All("g", Labeling(v),
                    All("H", App("Digraph", w), All("h", Labeling(w), assumptions)))))));
        var baseVertices = App("Fin", D(3));
        var edgeless = App("edgeless", baseVertices);
        var baseLabel = OffsetLabel(baseVertices, 1);
        Formula Attains(Formula order, Formula count)
        {
            var ornamentVertices = App("Fin", order);
            var ornamentLabel = OffsetLabel(ornamentVertices, 4);
            return Some("H", App("Digraph", ornamentVertices), And(App("IsDDMLabeling", edgeless, baseLabel),
                And(Attachment(edgeless, baseLabel, ornament, ornamentLabel), Equal(arcs, count))));
        }
        var twelve = Attains(D(1, 2), D(1, 0));
        var upper = All("k", F.Id("Nat"), Implies(Le(D(1, 3), k), Attains(k, D(9))));
        return And(lower, And(twelve, upper));
    }

    private static Formula OffsetLabel(Formula vertices, byte offset)
    {
        var i = F.Id("i");
        return Seq(Open, Open, i, Colon, Sp, vertices, Close, Sp, Mapsto, Sp,
            App("Int.ofNat", App("Fin.val", i)), Sp, Plus, Sp, D(offset), Close);
    }
    private static Formula Labeling(Formula vertices) => new Formula.TypeArrow(vertices, F.Id("Int"));
    private static Formula Attachment(Formula graph, Formula g, Formula ornament, Formula h) =>
        App("WeightedSum.UnshiftedAttachment", D(3), graph, g, ornament, h);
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
