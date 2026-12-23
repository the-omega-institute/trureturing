using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class RadiusSixRowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSixRows.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact intervals at radius six.",
        H("Exact intervals at radius six"),
        Blocks(
            Paragraph(Text("At n=6 and width 192, all 193 decoded row pairs agree with halfplane clipping at erosion radii zero "
                + "and seven. The signed endpoint at row j in each packed column is ⌊column/1024ʲ⌋ mod 1024−512, with "
                + "an empty row outside the inclusive index range.")),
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
        Proof("dirs6_eq", "MehrdadSixBases.dirs6_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(6), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs6"))))),
        Proof("gens6_eq", "MehrdadSixBases.gens6_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(6), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens6"))))),
        Proof("facets6_0", "MehrdadSixBases.facets6_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 0, 1, -1, 0, 0, 1, 0, 192)))),
        Proof("facets6_1", "MehrdadSixBases.facets6_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -6, 6, 1, 1251, -6, -1, -93)))),
        Proof("facets6_2", "MehrdadSixBases.facets6_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -5, 5, 1, 1060, -5, -1, -92)))),
        Proof("facets6_3", "MehrdadSixBases.facets6_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -4, 4, 1, 870, -4, -1, -90)))),
        Proof("facets6_4", "MehrdadSixBases.facets6_4", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -3, 3, 1, 681, -3, -1, -87)))),
        Proof("facets6_5", "MehrdadSixBases.facets6_5", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -2, 2, 1, 495, -2, -1, -81)))),
        Proof("facets6_6", "MehrdadSixBases.facets6_6", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, -1, 1, 1, 320, -1, -1, -64)))),
        Proof("facets6_7", "MehrdadSixBases.facets6_7", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 0, 0, 1, 192, 0, -1, 0)))),
        Proof("facets6_8", "MehrdadSixBases.facets6_8", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 1, -1, 1, 128, 1, -1, 128)))),
        Proof("facets6_9", "MehrdadSixBases.facets6_9", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 2, -2, 1, 111, 2, -1, 303)))),
        Proof("facets6_10", "MehrdadSixBases.facets6_10", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 3, -3, 1, 105, 3, -1, 489)))),
        Proof("facets6_11", "MehrdadSixBases.facets6_11", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 4, -4, 1, 102, 4, -1, 678)))),
        Proof("facets6_12", "MehrdadSixBases.facets6_12", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 5, -5, 1, 100, 5, -1, 868)))),
        Proof("facets6_13", "MehrdadSixBases.facets6_13", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 1, 6, -6, 1, 99, 6, -1, 1059)))),
        Proof("facets6_14", "MehrdadSixBases.facets6_14", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, -5, 5, 2, 1175, -5, -2, -169)))),
        Proof("facets6_15", "MehrdadSixBases.facets6_15", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, -3, 3, 2, 809, -3, -2, -151)))),
        Proof("facets6_16", "MehrdadSixBases.facets6_16", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, -1, 1, 2, 495, -1, -2, -81)))),
        Proof("facets6_17", "MehrdadSixBases.facets6_17", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, 1, -1, 2, 303, 1, -2, 111)))),
        Proof("facets6_18", "MehrdadSixBases.facets6_18", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, 3, -3, 2, 233, 3, -2, 425)))),
        Proof("facets6_19", "MehrdadSixBases.facets6_19", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 2, 5, -5, 2, 215, 5, -2, 791)))),
        Proof("facets6_20", "MehrdadSixBases.facets6_20", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, -5, 5, 3, 1303, -5, -3, -233)))),
        Proof("facets6_21", "MehrdadSixBases.facets6_21", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, -4, 4, 3, 1126, -4, -3, -218)))),
        Proof("facets6_22", "MehrdadSixBases.facets6_22", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, -2, 2, 3, 809, -2, -3, -151)))),
        Proof("facets6_23", "MehrdadSixBases.facets6_23", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, -1, 1, 3, 681, -1, -3, -87)))),
        Proof("facets6_24", "MehrdadSixBases.facets6_24", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, 1, -1, 3, 489, 1, -3, 105)))),
        Proof("facets6_25", "MehrdadSixBases.facets6_25", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, 2, -2, 3, 425, 2, -3, 233)))),
        Proof("facets6_26", "MehrdadSixBases.facets6_26", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, 4, -4, 3, 358, 4, -3, 550)))),
        Proof("facets6_27", "MehrdadSixBases.facets6_27", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 3, 5, -5, 3, 343, 5, -3, 727)))),
        Proof("facets6_28", "MehrdadSixBases.facets6_28", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, -5, 5, 4, 1444, -5, -4, -284)))),
        Proof("facets6_29", "MehrdadSixBases.facets6_29", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, -3, 3, 4, 1126, -3, -4, -218)))),
        Proof("facets6_30", "MehrdadSixBases.facets6_30", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, -1, 1, 4, 870, -1, -4, -90)))),
        Proof("facets6_31", "MehrdadSixBases.facets6_31", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, 1, -1, 4, 678, 1, -4, 102)))),
        Proof("facets6_32", "MehrdadSixBases.facets6_32", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, 3, -3, 4, 550, 3, -4, 358)))),
        Proof("facets6_33", "MehrdadSixBases.facets6_33", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 4, 5, -5, 4, 484, 5, -4, 676)))),
        Proof("facets6_34", "MehrdadSixBases.facets6_34", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, -6, 6, 5, 1763, -6, -5, -349)))),
        Proof("facets6_35", "MehrdadSixBases.facets6_35", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, -4, 4, 5, 1444, -4, -5, -284)))),
        Proof("facets6_36", "MehrdadSixBases.facets6_36", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, -3, 3, 5, 1303, -3, -5, -233)))),
        Proof("facets6_37", "MehrdadSixBases.facets6_37", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, -2, 2, 5, 1175, -2, -5, -169)))),
        Proof("facets6_38", "MehrdadSixBases.facets6_38", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, -1, 1, 5, 1060, -1, -5, -92)))),
        Proof("facets6_39", "MehrdadSixBases.facets6_39", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, 1, -1, 5, 868, 1, -5, 100)))),
        Proof("facets6_40", "MehrdadSixBases.facets6_40", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, 2, -2, 5, 791, 2, -5, 215)))),
        Proof("facets6_41", "MehrdadSixBases.facets6_41", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, 3, -3, 5, 727, 3, -5, 343)))),
        Proof("facets6_42", "MehrdadSixBases.facets6_42", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, 4, -4, 5, 676, 4, -5, 484)))),
        Proof("facets6_43", "MehrdadSixBases.facets6_43", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 5, 6, -6, 5, 611, 6, -5, 803)))),
        Proof("facets6_44", "MehrdadSixBases.facets6_44", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 6, -5, 5, 6, 1763, -5, -6, -349)))),
        Proof("facets6_45", "MehrdadSixBases.facets6_45", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 6, -1, 1, 6, 1251, -1, -6, -93)))),
        Proof("facets6_46", "MehrdadSixBases.facets6_46", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 6, 1, -1, 6, 1059, 1, -6, 99)))),
        Proof("facets6_47", "MehrdadSixBases.facets6_47", StatementSource.FromAuthor(Disp(FacetPairIs("gens6", 6, 5, -5, 6, 803, 5, -6, 611)))),
        Proof("facets6_eq", "MehrdadSixBases.facets6_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(6), Thin, Num(192), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit6"))))),
        Proof("rows6_covered_0", "MehrdadSixBases.rows6_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 0, 4)))),
        Proof("rows6_covered_4", "MehrdadSixBases.rows6_covered_4", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 4, 8)))),
        Proof("rows6_covered_8", "MehrdadSixBases.rows6_covered_8", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 8, 12)))),
        Proof("rows6_covered_12", "MehrdadSixBases.rows6_covered_12", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 12, 16)))),
        Proof("rows6_covered_16", "MehrdadSixBases.rows6_covered_16", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 16, 20)))),
        Proof("rows6_covered_20", "MehrdadSixBases.rows6_covered_20", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 20, 24)))),
        Proof("rows6_covered_24", "MehrdadSixBases.rows6_covered_24", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 24, 28)))),
        Proof("rows6_covered_28", "MehrdadSixBases.rows6_covered_28", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 28, 32)))),
        Proof("rows6_covered_32", "MehrdadSixBases.rows6_covered_32", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 32, 36)))),
        Proof("rows6_covered_36", "MehrdadSixBases.rows6_covered_36", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 36, 40)))),
        Proof("rows6_covered_40", "MehrdadSixBases.rows6_covered_40", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 40, 44)))),
        Proof("rows6_covered_44", "MehrdadSixBases.rows6_covered_44", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 44, 48)))),
        Proof("rows6_covered_48", "MehrdadSixBases.rows6_covered_48", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 48, 52)))),
        Proof("rows6_covered_52", "MehrdadSixBases.rows6_covered_52", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 52, 56)))),
        Proof("rows6_covered_56", "MehrdadSixBases.rows6_covered_56", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 56, 60)))),
        Proof("rows6_covered_60", "MehrdadSixBases.rows6_covered_60", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 60, 64)))),
        Proof("rows6_covered_64", "MehrdadSixBases.rows6_covered_64", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 64, 68)))),
        Proof("rows6_covered_68", "MehrdadSixBases.rows6_covered_68", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 68, 72)))),
        Proof("rows6_covered_72", "MehrdadSixBases.rows6_covered_72", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 72, 76)))),
        Proof("rows6_covered_76", "MehrdadSixBases.rows6_covered_76", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 76, 80)))),
        Proof("rows6_covered_80", "MehrdadSixBases.rows6_covered_80", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 80, 84)))),
        Proof("rows6_covered_84", "MehrdadSixBases.rows6_covered_84", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 84, 88)))),
        Proof("rows6_covered_88", "MehrdadSixBases.rows6_covered_88", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 88, 92)))),
        Proof("rows6_covered_92", "MehrdadSixBases.rows6_covered_92", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 92, 96)))),
        Proof("rows6_covered_96", "MehrdadSixBases.rows6_covered_96", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 96, 100)))),
        Proof("rows6_covered_100", "MehrdadSixBases.rows6_covered_100", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 100, 104)))),
        Proof("rows6_covered_104", "MehrdadSixBases.rows6_covered_104", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 104, 108)))),
        Proof("rows6_covered_108", "MehrdadSixBases.rows6_covered_108", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 108, 112)))),
        Proof("rows6_covered_112", "MehrdadSixBases.rows6_covered_112", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 112, 116)))),
        Proof("rows6_covered_116", "MehrdadSixBases.rows6_covered_116", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 116, 120)))),
        Proof("rows6_covered_120", "MehrdadSixBases.rows6_covered_120", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 120, 124)))),
        Proof("rows6_covered_124", "MehrdadSixBases.rows6_covered_124", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 124, 128)))),
        Proof("rows6_covered_128", "MehrdadSixBases.rows6_covered_128", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 128, 132)))),
        Proof("rows6_covered_132", "MehrdadSixBases.rows6_covered_132", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 132, 136)))),
        Proof("rows6_covered_136", "MehrdadSixBases.rows6_covered_136", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 136, 140)))),
        Proof("rows6_covered_140", "MehrdadSixBases.rows6_covered_140", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 140, 144)))),
        Proof("rows6_covered_144", "MehrdadSixBases.rows6_covered_144", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 144, 148)))),
        Proof("rows6_covered_148", "MehrdadSixBases.rows6_covered_148", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 148, 152)))),
        Proof("rows6_covered_152", "MehrdadSixBases.rows6_covered_152", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 152, 156)))),
        Proof("rows6_covered_156", "MehrdadSixBases.rows6_covered_156", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 156, 160)))),
        Proof("rows6_covered_160", "MehrdadSixBases.rows6_covered_160", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 160, 164)))),
        Proof("rows6_covered_164", "MehrdadSixBases.rows6_covered_164", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 164, 168)))),
        Proof("rows6_covered_168", "MehrdadSixBases.rows6_covered_168", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 168, 172)))),
        Proof("rows6_covered_172", "MehrdadSixBases.rows6_covered_172", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 172, 176)))),
        Proof("rows6_covered_176", "MehrdadSixBases.rows6_covered_176", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 176, 180)))),
        Proof("rows6_covered_180", "MehrdadSixBases.rows6_covered_180", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 180, 184)))),
        Proof("rows6_covered_184", "MehrdadSixBases.rows6_covered_184", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 184, 188)))),
        Proof("rows6_covered_188", "MehrdadSixBases.rows6_covered_188", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 188, 192)))),
        Proof("rows6_covered_192", "MehrdadSixBases.rows6_covered_192", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 192, 193)))),
        Proof("rows6_covered", "MehrdadSixBases.rows6_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(6, 192, "rows6", 0, 193))))
    ];
}
