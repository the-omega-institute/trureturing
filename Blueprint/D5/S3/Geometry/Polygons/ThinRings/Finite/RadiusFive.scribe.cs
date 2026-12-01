using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class RadiusFiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusFive.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The radius-five row certificate.",
        H("The radius-five row certificate"),
        Blocks(
            Paragraph(Text("At n=5 and width 129, every decoded row on y=0 through 129 equals the pair of intervals obtained by "
                + "clipping the outer halfplanes and their radius-6 erosions. The resulting closed shell neighborhoods "
                + "all have at least Q(5)=61 sites.")),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

    private static DocumentBlock Proof(string name, string leanName, StatementSource statement) => Describe.Lean(
        DescribeId.Create("proof-" + name.Replace("_", "-").ToLowerInvariant()),
        DeclarationHandle.Create(Module + name),
        H(name),
        statement,
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text("Lean declaration `" + leanName + "`."))),
        DescribeRole.Theorem);
    private static Formula CertificateName(string value) => Seq(Name("MehrdadSixBases"), Dot, Name(value));

    private static Formula RowsAgreeOn(int radius, int width, string rows, int lower, int upper) =>
        Seq(CertificateName("OnRows"), Thin, Open, Name("fun"), Thin, Id("j"), Thin, Eq, Gt, Thin,
            CertificateName("tableRow"), Thin, Num(width), Thin, CertificateName(rows), Thin, Cast, Id("j"),
            Thin, Eq, Thin, CertificateName("calcRow"), Thin, Open, CertificateName("facets"), Thin,
            Num(radius), Thin, Num(width), Close, Thin, Num(radius), Thin, Num(width), Thin, Cast, Id("j"),
            Close, Thin, Num(lower), Thin, Num(upper));

    private static Formula CountsHoldOn(int radius, int width, string rows, int lower, int upper) =>
        Seq(CertificateName("OnRows"), Thin, Open, Name("fun"), Thin, Id("j"), Thin, Eq, Gt, Thin,
            CertificateName("checkRow"), Thin, Num(radius), Thin, Open, CertificateName("tableRow"),
            Thin, Num(width), Thin, CertificateName(rows), Close, Thin, Cast, Id("j"), Thin, Eq, Thin,
            Name("true"), Close, Thin, Num(lower), Thin, Num(upper));

    private static Formula FacetPairIs(string generators, int x, int y,
        int firstA, int firstB, int firstC, int secondA, int secondB, int secondC) =>
        Seq(CertificateName("facetPair"), Thin, CertificateName(generators), Thin, Open, Signed(x),
            Comma, Thin, Signed(y), Close, Thin, Eq, Thin, OpenBracket,
            Halfplane(firstA, firstB, firstC), Comma, Thin, Halfplane(secondA, secondB, secondC), CloseBracket);

    private static Formula Halfplane(int a, int b, int c) =>
        Seq(OpenBrace, Id("a"), Colon, Eq, Signed(a), Comma, Thin, Id("b"), Colon, Eq, Signed(b),
            Comma, Thin, Id("c"), Colon, Eq, Signed(c), CloseBrace);

    private static Formula Signed(int value) =>
        value < 0 ? new Formula.Negate(Num(-value)) : Num(value);
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("dirs5_eq", "MehrdadSixBases.dirs5_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(5), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs5"))))),
        Proof("gens5_eq", "MehrdadSixBases.gens5_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(5), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens5"))))),
        Proof("facets5_0", "MehrdadSixBases.facets5_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 0, 1, -1, 0, 0, 1, 0, 129)))),
        Proof("facets5_1", "MehrdadSixBases.facets5_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, -5, 5, 1, 712, -5, -1, -62)))),
        Proof("facets5_2", "MehrdadSixBases.facets5_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, -4, 4, 1, 584, -4, -1, -61)))),
        Proof("facets5_3", "MehrdadSixBases.facets5_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, -3, 3, 1, 457, -3, -1, -59)))),
        Proof("facets5_4", "MehrdadSixBases.facets5_4", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, -2, 2, 1, 332, -2, -1, -55)))),
        Proof("facets5_5", "MehrdadSixBases.facets5_5", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, -1, 1, 1, 215, -1, -1, -43)))),
        Proof("facets5_6", "MehrdadSixBases.facets5_6", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 0, 0, 1, 129, 0, -1, 0)))),
        Proof("facets5_7", "MehrdadSixBases.facets5_7", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 1, -1, 1, 86, 1, -1, 86)))),
        Proof("facets5_8", "MehrdadSixBases.facets5_8", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 2, -2, 1, 74, 2, -1, 203)))),
        Proof("facets5_9", "MehrdadSixBases.facets5_9", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 3, -3, 1, 70, 3, -1, 328)))),
        Proof("facets5_10", "MehrdadSixBases.facets5_10", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 4, -4, 1, 68, 4, -1, 455)))),
        Proof("facets5_11", "MehrdadSixBases.facets5_11", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 1, 5, -5, 1, 67, 5, -1, 583)))),
        Proof("facets5_12", "MehrdadSixBases.facets5_12", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, -5, 5, 2, 788, -5, -2, -115)))),
        Proof("facets5_13", "MehrdadSixBases.facets5_13", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, -3, 3, 2, 543, -3, -2, -102)))),
        Proof("facets5_14", "MehrdadSixBases.facets5_14", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, -1, 1, 2, 332, -1, -2, -55)))),
        Proof("facets5_15", "MehrdadSixBases.facets5_15", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, 1, -1, 2, 203, 1, -2, 74)))),
        Proof("facets5_16", "MehrdadSixBases.facets5_16", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, 3, -3, 2, 156, 3, -2, 285)))),
        Proof("facets5_17", "MehrdadSixBases.facets5_17", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 2, 5, -5, 2, 143, 5, -2, 530)))),
        Proof("facets5_18", "MehrdadSixBases.facets5_18", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, -5, 5, 3, 874, -5, -3, -158)))),
        Proof("facets5_19", "MehrdadSixBases.facets5_19", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, -4, 4, 3, 756, -4, -3, -147)))),
        Proof("facets5_20", "MehrdadSixBases.facets5_20", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, -2, 2, 3, 543, -2, -3, -102)))),
        Proof("facets5_21", "MehrdadSixBases.facets5_21", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, -1, 1, 3, 457, -1, -3, -59)))),
        Proof("facets5_22", "MehrdadSixBases.facets5_22", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, 1, -1, 3, 328, 1, -3, 70)))),
        Proof("facets5_23", "MehrdadSixBases.facets5_23", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, 2, -2, 3, 285, 2, -3, 156)))),
        Proof("facets5_24", "MehrdadSixBases.facets5_24", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, 4, -4, 3, 240, 4, -3, 369)))),
        Proof("facets5_25", "MehrdadSixBases.facets5_25", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 3, 5, -5, 3, 229, 5, -3, 487)))),
        Proof("facets5_26", "MehrdadSixBases.facets5_26", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, -5, 5, 4, 970, -5, -4, -191)))),
        Proof("facets5_27", "MehrdadSixBases.facets5_27", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, -3, 3, 4, 756, -3, -4, -147)))),
        Proof("facets5_28", "MehrdadSixBases.facets5_28", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, -1, 1, 4, 584, -1, -4, -61)))),
        Proof("facets5_29", "MehrdadSixBases.facets5_29", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, 1, -1, 4, 455, 1, -4, 68)))),
        Proof("facets5_30", "MehrdadSixBases.facets5_30", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, 3, -3, 4, 369, 3, -4, 240)))),
        Proof("facets5_31", "MehrdadSixBases.facets5_31", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 4, 5, -5, 4, 325, 5, -4, 454)))),
        Proof("facets5_32", "MehrdadSixBases.facets5_32", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, -4, 4, 5, 970, -4, -5, -191)))),
        Proof("facets5_33", "MehrdadSixBases.facets5_33", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, -3, 3, 5, 874, -3, -5, -158)))),
        Proof("facets5_34", "MehrdadSixBases.facets5_34", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, -2, 2, 5, 788, -2, -5, -115)))),
        Proof("facets5_35", "MehrdadSixBases.facets5_35", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, -1, 1, 5, 712, -1, -5, -62)))),
        Proof("facets5_36", "MehrdadSixBases.facets5_36", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, 1, -1, 5, 583, 1, -5, 67)))),
        Proof("facets5_37", "MehrdadSixBases.facets5_37", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, 2, -2, 5, 530, 2, -5, 143)))),
        Proof("facets5_38", "MehrdadSixBases.facets5_38", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, 3, -3, 5, 487, 3, -5, 229)))),
        Proof("facets5_39", "MehrdadSixBases.facets5_39", StatementSource.FromAuthor(Disp(FacetPairIs("gens5", 5, 4, -4, 5, 454, 4, -5, 325)))),
        Proof("facets5_eq", "MehrdadSixBases.facets5_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(5), Thin, Num(129), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit5"))))),
        Proof("rows5_covered_0", "MehrdadSixBases.rows5_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 0, 4)))),
        Proof("rows5_covered_4", "MehrdadSixBases.rows5_covered_4", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 4, 8)))),
        Proof("rows5_covered_8", "MehrdadSixBases.rows5_covered_8", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 8, 12)))),
        Proof("rows5_covered_12", "MehrdadSixBases.rows5_covered_12", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 12, 16)))),
        Proof("rows5_covered_16", "MehrdadSixBases.rows5_covered_16", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 16, 20)))),
        Proof("rows5_covered_20", "MehrdadSixBases.rows5_covered_20", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 20, 24)))),
        Proof("rows5_covered_24", "MehrdadSixBases.rows5_covered_24", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 24, 28)))),
        Proof("rows5_covered_28", "MehrdadSixBases.rows5_covered_28", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 28, 32)))),
        Proof("rows5_covered_32", "MehrdadSixBases.rows5_covered_32", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 32, 36)))),
        Proof("rows5_covered_36", "MehrdadSixBases.rows5_covered_36", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 36, 40)))),
        Proof("rows5_covered_40", "MehrdadSixBases.rows5_covered_40", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 40, 44)))),
        Proof("rows5_covered_44", "MehrdadSixBases.rows5_covered_44", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 44, 48)))),
        Proof("rows5_covered_48", "MehrdadSixBases.rows5_covered_48", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 48, 52)))),
        Proof("rows5_covered_52", "MehrdadSixBases.rows5_covered_52", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 52, 56)))),
        Proof("rows5_covered_56", "MehrdadSixBases.rows5_covered_56", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 56, 60)))),
        Proof("rows5_covered_60", "MehrdadSixBases.rows5_covered_60", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 60, 64)))),
        Proof("rows5_covered_64", "MehrdadSixBases.rows5_covered_64", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 64, 68)))),
        Proof("rows5_covered_68", "MehrdadSixBases.rows5_covered_68", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 68, 72)))),
        Proof("rows5_covered_72", "MehrdadSixBases.rows5_covered_72", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 72, 76)))),
        Proof("rows5_covered_76", "MehrdadSixBases.rows5_covered_76", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 76, 80)))),
        Proof("rows5_covered_80", "MehrdadSixBases.rows5_covered_80", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 80, 84)))),
        Proof("rows5_covered_84", "MehrdadSixBases.rows5_covered_84", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 84, 88)))),
        Proof("rows5_covered_88", "MehrdadSixBases.rows5_covered_88", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 88, 92)))),
        Proof("rows5_covered_92", "MehrdadSixBases.rows5_covered_92", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 92, 96)))),
        Proof("rows5_covered_96", "MehrdadSixBases.rows5_covered_96", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 96, 100)))),
        Proof("rows5_covered_100", "MehrdadSixBases.rows5_covered_100", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 100, 104)))),
        Proof("rows5_covered_104", "MehrdadSixBases.rows5_covered_104", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 104, 108)))),
        Proof("rows5_covered_108", "MehrdadSixBases.rows5_covered_108", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 108, 112)))),
        Proof("rows5_covered_112", "MehrdadSixBases.rows5_covered_112", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 112, 116)))),
        Proof("rows5_covered_116", "MehrdadSixBases.rows5_covered_116", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 116, 120)))),
        Proof("rows5_covered_120", "MehrdadSixBases.rows5_covered_120", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 120, 124)))),
        Proof("rows5_covered_124", "MehrdadSixBases.rows5_covered_124", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 124, 128)))),
        Proof("rows5_covered_128", "MehrdadSixBases.rows5_covered_128", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 128, 130)))),
        Proof("rows5_covered", "MehrdadSixBases.rows5_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(5, 129, "rows5", 0, 130)))),
        Proof("count5_covered_0", "MehrdadSixBases.count5_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 0, 2)))),
        Proof("count5_covered_2", "MehrdadSixBases.count5_covered_2", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 2, 4)))),
        Proof("count5_covered_4", "MehrdadSixBases.count5_covered_4", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 4, 6)))),
        Proof("count5_covered_6", "MehrdadSixBases.count5_covered_6", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 6, 8)))),
        Proof("count5_covered_8", "MehrdadSixBases.count5_covered_8", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 8, 10)))),
        Proof("count5_covered_10", "MehrdadSixBases.count5_covered_10", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 10, 12)))),
        Proof("count5_covered_12", "MehrdadSixBases.count5_covered_12", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 12, 14)))),
        Proof("count5_covered_14", "MehrdadSixBases.count5_covered_14", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 14, 16)))),
        Proof("count5_covered_16", "MehrdadSixBases.count5_covered_16", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 16, 18)))),
        Proof("count5_covered_18", "MehrdadSixBases.count5_covered_18", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 18, 20)))),
        Proof("count5_covered_20", "MehrdadSixBases.count5_covered_20", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 20, 22)))),
        Proof("count5_covered_22", "MehrdadSixBases.count5_covered_22", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 22, 24)))),
        Proof("count5_covered_24", "MehrdadSixBases.count5_covered_24", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 24, 26)))),
        Proof("count5_covered_26", "MehrdadSixBases.count5_covered_26", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 26, 28)))),
        Proof("count5_covered_28", "MehrdadSixBases.count5_covered_28", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 28, 30)))),
        Proof("count5_covered_30", "MehrdadSixBases.count5_covered_30", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 30, 32)))),
        Proof("count5_covered_32", "MehrdadSixBases.count5_covered_32", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 32, 34)))),
        Proof("count5_covered_34", "MehrdadSixBases.count5_covered_34", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 34, 36)))),
        Proof("count5_covered_36", "MehrdadSixBases.count5_covered_36", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 36, 38)))),
        Proof("count5_covered_38", "MehrdadSixBases.count5_covered_38", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 38, 40)))),
        Proof("count5_covered_40", "MehrdadSixBases.count5_covered_40", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 40, 42)))),
        Proof("count5_covered_42", "MehrdadSixBases.count5_covered_42", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 42, 44)))),
        Proof("count5_covered_44", "MehrdadSixBases.count5_covered_44", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 44, 46)))),
        Proof("count5_covered_46", "MehrdadSixBases.count5_covered_46", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 46, 48)))),
        Proof("count5_covered_48", "MehrdadSixBases.count5_covered_48", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 48, 50)))),
        Proof("count5_covered_50", "MehrdadSixBases.count5_covered_50", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 50, 52)))),
        Proof("count5_covered_52", "MehrdadSixBases.count5_covered_52", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 52, 54)))),
        Proof("count5_covered_54", "MehrdadSixBases.count5_covered_54", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 54, 56)))),
        Proof("count5_covered_56", "MehrdadSixBases.count5_covered_56", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 56, 58)))),
        Proof("count5_covered_58", "MehrdadSixBases.count5_covered_58", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 58, 60)))),
        Proof("count5_covered_60", "MehrdadSixBases.count5_covered_60", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 60, 62)))),
        Proof("count5_covered_62", "MehrdadSixBases.count5_covered_62", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 62, 64)))),
        Proof("count5_covered_64", "MehrdadSixBases.count5_covered_64", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 64, 66)))),
        Proof("count5_covered_66", "MehrdadSixBases.count5_covered_66", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 66, 68)))),
        Proof("count5_covered_68", "MehrdadSixBases.count5_covered_68", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 68, 70)))),
        Proof("count5_covered_70", "MehrdadSixBases.count5_covered_70", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 70, 72)))),
        Proof("count5_covered_72", "MehrdadSixBases.count5_covered_72", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 72, 74)))),
        Proof("count5_covered_74", "MehrdadSixBases.count5_covered_74", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 74, 76)))),
        Proof("count5_covered_76", "MehrdadSixBases.count5_covered_76", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 76, 78)))),
        Proof("count5_covered_78", "MehrdadSixBases.count5_covered_78", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 78, 80)))),
        Proof("count5_covered_80", "MehrdadSixBases.count5_covered_80", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 80, 82)))),
        Proof("count5_covered_82", "MehrdadSixBases.count5_covered_82", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 82, 84)))),
        Proof("count5_covered_84", "MehrdadSixBases.count5_covered_84", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 84, 86)))),
        Proof("count5_covered_86", "MehrdadSixBases.count5_covered_86", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 86, 88)))),
        Proof("count5_covered_88", "MehrdadSixBases.count5_covered_88", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 88, 90)))),
        Proof("count5_covered_90", "MehrdadSixBases.count5_covered_90", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 90, 92)))),
        Proof("count5_covered_92", "MehrdadSixBases.count5_covered_92", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 92, 94)))),
        Proof("count5_covered_94", "MehrdadSixBases.count5_covered_94", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 94, 96)))),
        Proof("count5_covered_96", "MehrdadSixBases.count5_covered_96", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 96, 98)))),
        Proof("count5_covered_98", "MehrdadSixBases.count5_covered_98", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 98, 100)))),
        Proof("count5_covered_100", "MehrdadSixBases.count5_covered_100", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 100, 102)))),
        Proof("count5_covered_102", "MehrdadSixBases.count5_covered_102", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 102, 104)))),
        Proof("count5_covered_104", "MehrdadSixBases.count5_covered_104", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 104, 106)))),
        Proof("count5_covered_106", "MehrdadSixBases.count5_covered_106", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 106, 108)))),
        Proof("count5_covered_108", "MehrdadSixBases.count5_covered_108", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 108, 110)))),
        Proof("count5_covered_110", "MehrdadSixBases.count5_covered_110", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 110, 112)))),
        Proof("count5_covered_112", "MehrdadSixBases.count5_covered_112", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 112, 114)))),
        Proof("count5_covered_114", "MehrdadSixBases.count5_covered_114", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 114, 116)))),
        Proof("count5_covered_116", "MehrdadSixBases.count5_covered_116", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 116, 118)))),
        Proof("count5_covered_118", "MehrdadSixBases.count5_covered_118", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 118, 120)))),
        Proof("count5_covered_120", "MehrdadSixBases.count5_covered_120", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 120, 122)))),
        Proof("count5_covered_122", "MehrdadSixBases.count5_covered_122", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 122, 124)))),
        Proof("count5_covered_124", "MehrdadSixBases.count5_covered_124", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 124, 126)))),
        Proof("count5_covered_126", "MehrdadSixBases.count5_covered_126", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 126, 128)))),
        Proof("count5_covered_128", "MehrdadSixBases.count5_covered_128", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 128, 130)))),
        Proof("count5_covered", "MehrdadSixBases.count5_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(5, 129, "rows5", 0, 130)))),
        Proof("base5", "MehrdadSixBases.base5", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(5), Thin, Num(129)))))
    ];
}
