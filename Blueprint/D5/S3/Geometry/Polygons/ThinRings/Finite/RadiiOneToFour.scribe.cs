using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class RadiiOneToFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/RadiiOneToFour.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Certificates for radii one through four.",
        H("Certificates for radii one through four"),
        Blocks(
            Paragraph(Text("For n=1,2,3,4, the respective widths are 3, 12, 33, 66 and the thresholds Q(n)=2n²+2n+1 are 5, 13, "
                + "25, 41. At each radius, every decoded interval pair on y=0 through w equals the pair obtained by "
                + "clipping the outer and eroded halfplanes. The row checks give the corresponding threshold at every "
                + "site of the finite shell.")),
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
        Proof("dirs1_eq", "MehrdadSixBases.dirs1_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(1), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs1"))))),
        Proof("gens1_eq", "MehrdadSixBases.gens1_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(1), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens1"))))),
        Proof("facets1_0", "MehrdadSixBases.facets1_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens1", 0, 1, -1, 0, 0, 1, 0, 3)))),
        Proof("facets1_1", "MehrdadSixBases.facets1_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens1", 1, -1, 1, 1, 5, -1, -1, -1)))),
        Proof("facets1_2", "MehrdadSixBases.facets1_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens1", 1, 0, 0, 1, 3, 0, -1, 0)))),
        Proof("facets1_3", "MehrdadSixBases.facets1_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens1", 1, 1, -1, 1, 2, 1, -1, 2)))),
        Proof("facets1_eq", "MehrdadSixBases.facets1_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(1), Thin, Num(3), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit1"))))),
        Proof("rows1_covered_0", "MehrdadSixBases.rows1_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(1, 3, "rows1", 0, 4)))),
        Proof("rows1_covered", "MehrdadSixBases.rows1_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(1, 3, "rows1", 0, 4)))),
        Proof("count1_covered_0", "MehrdadSixBases.count1_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(1, 3, "rows1", 0, 4)))),
        Proof("count1_covered", "MehrdadSixBases.count1_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(1, 3, "rows1", 0, 4)))),
        Proof("base1", "MehrdadSixBases.base1", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(1), Thin, Num(3))))),
        Proof("dirs2_eq", "MehrdadSixBases.dirs2_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(2), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs2"))))),
        Proof("gens2_eq", "MehrdadSixBases.gens2_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(2), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens2"))))),
        Proof("facets2_0", "MehrdadSixBases.facets2_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 0, 1, -1, 0, 0, 1, 0, 12)))),
        Proof("facets2_1", "MehrdadSixBases.facets2_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 1, -2, 2, 1, 31, -2, -1, -5)))),
        Proof("facets2_2", "MehrdadSixBases.facets2_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 1, -1, 1, 1, 20, -1, -1, -4)))),
        Proof("facets2_3", "MehrdadSixBases.facets2_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 1, 0, 0, 1, 12, 0, -1, 0)))),
        Proof("facets2_4", "MehrdadSixBases.facets2_4", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 1, 1, -1, 1, 8, 1, -1, 8)))),
        Proof("facets2_5", "MehrdadSixBases.facets2_5", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 1, 2, -2, 1, 7, 2, -1, 19)))),
        Proof("facets2_6", "MehrdadSixBases.facets2_6", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 2, -1, 1, 2, 31, -1, -2, -5)))),
        Proof("facets2_7", "MehrdadSixBases.facets2_7", StatementSource.FromAuthor(Disp(FacetPairIs("gens2", 2, 1, -1, 2, 19, 1, -2, 7)))),
        Proof("facets2_eq", "MehrdadSixBases.facets2_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(2), Thin, Num(12), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit2"))))),
        Proof("rows2_covered_0", "MehrdadSixBases.rows2_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(2, 12, "rows2", 0, 4)))),
        Proof("rows2_covered_4", "MehrdadSixBases.rows2_covered_4", StatementSource.FromAuthor(Disp(RowsAgreeOn(2, 12, "rows2", 4, 8)))),
        Proof("rows2_covered_8", "MehrdadSixBases.rows2_covered_8", StatementSource.FromAuthor(Disp(RowsAgreeOn(2, 12, "rows2", 8, 12)))),
        Proof("rows2_covered_12", "MehrdadSixBases.rows2_covered_12", StatementSource.FromAuthor(Disp(RowsAgreeOn(2, 12, "rows2", 12, 13)))),
        Proof("rows2_covered", "MehrdadSixBases.rows2_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(2, 12, "rows2", 0, 13)))),
        Proof("count2_covered_0", "MehrdadSixBases.count2_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(2, 12, "rows2", 0, 4)))),
        Proof("count2_covered_4", "MehrdadSixBases.count2_covered_4", StatementSource.FromAuthor(Disp(CountsHoldOn(2, 12, "rows2", 4, 8)))),
        Proof("count2_covered_8", "MehrdadSixBases.count2_covered_8", StatementSource.FromAuthor(Disp(CountsHoldOn(2, 12, "rows2", 8, 12)))),
        Proof("count2_covered_12", "MehrdadSixBases.count2_covered_12", StatementSource.FromAuthor(Disp(CountsHoldOn(2, 12, "rows2", 12, 13)))),
        Proof("count2_covered", "MehrdadSixBases.count2_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(2, 12, "rows2", 0, 13)))),
        Proof("base2", "MehrdadSixBases.base2", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(2), Thin, Num(12))))),
        Proof("dirs3_eq", "MehrdadSixBases.dirs3_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(3), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs3"))))),
        Proof("gens3_eq", "MehrdadSixBases.gens3_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(3), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens3"))))),
        Proof("facets3_0", "MehrdadSixBases.facets3_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 0, 1, -1, 0, 0, 1, 0, 33)))),
        Proof("facets3_1", "MehrdadSixBases.facets3_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, -3, 3, 1, 117, -3, -1, -15)))),
        Proof("facets3_2", "MehrdadSixBases.facets3_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, -2, 2, 1, 85, -2, -1, -14)))),
        Proof("facets3_3", "MehrdadSixBases.facets3_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, -1, 1, 1, 55, -1, -1, -11)))),
        Proof("facets3_4", "MehrdadSixBases.facets3_4", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, 0, 0, 1, 33, 0, -1, 0)))),
        Proof("facets3_5", "MehrdadSixBases.facets3_5", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, 1, -1, 1, 22, 1, -1, 22)))),
        Proof("facets3_6", "MehrdadSixBases.facets3_6", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, 2, -2, 1, 19, 2, -1, 52)))),
        Proof("facets3_7", "MehrdadSixBases.facets3_7", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 1, 3, -3, 1, 18, 3, -1, 84)))),
        Proof("facets3_8", "MehrdadSixBases.facets3_8", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 2, -3, 3, 2, 139, -3, -2, -26)))),
        Proof("facets3_9", "MehrdadSixBases.facets3_9", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 2, -1, 1, 2, 85, -1, -2, -14)))),
        Proof("facets3_10", "MehrdadSixBases.facets3_10", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 2, 1, -1, 2, 52, 1, -2, 19)))),
        Proof("facets3_11", "MehrdadSixBases.facets3_11", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 2, 3, -3, 2, 40, 3, -2, 73)))),
        Proof("facets3_12", "MehrdadSixBases.facets3_12", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 3, -2, 2, 3, 139, -2, -3, -26)))),
        Proof("facets3_13", "MehrdadSixBases.facets3_13", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 3, -1, 1, 3, 117, -1, -3, -15)))),
        Proof("facets3_14", "MehrdadSixBases.facets3_14", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 3, 1, -1, 3, 84, 1, -3, 18)))),
        Proof("facets3_15", "MehrdadSixBases.facets3_15", StatementSource.FromAuthor(Disp(FacetPairIs("gens3", 3, 2, -2, 3, 73, 2, -3, 40)))),
        Proof("facets3_eq", "MehrdadSixBases.facets3_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(3), Thin, Num(33), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit3"))))),
        Proof("rows3_covered_0", "MehrdadSixBases.rows3_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 0, 4)))),
        Proof("rows3_covered_4", "MehrdadSixBases.rows3_covered_4", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 4, 8)))),
        Proof("rows3_covered_8", "MehrdadSixBases.rows3_covered_8", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 8, 12)))),
        Proof("rows3_covered_12", "MehrdadSixBases.rows3_covered_12", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 12, 16)))),
        Proof("rows3_covered_16", "MehrdadSixBases.rows3_covered_16", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 16, 20)))),
        Proof("rows3_covered_20", "MehrdadSixBases.rows3_covered_20", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 20, 24)))),
        Proof("rows3_covered_24", "MehrdadSixBases.rows3_covered_24", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 24, 28)))),
        Proof("rows3_covered_28", "MehrdadSixBases.rows3_covered_28", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 28, 32)))),
        Proof("rows3_covered_32", "MehrdadSixBases.rows3_covered_32", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 32, 34)))),
        Proof("rows3_covered", "MehrdadSixBases.rows3_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(3, 33, "rows3", 0, 34)))),
        Proof("count3_covered_0", "MehrdadSixBases.count3_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 0, 4)))),
        Proof("count3_covered_4", "MehrdadSixBases.count3_covered_4", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 4, 8)))),
        Proof("count3_covered_8", "MehrdadSixBases.count3_covered_8", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 8, 12)))),
        Proof("count3_covered_12", "MehrdadSixBases.count3_covered_12", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 12, 16)))),
        Proof("count3_covered_16", "MehrdadSixBases.count3_covered_16", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 16, 20)))),
        Proof("count3_covered_20", "MehrdadSixBases.count3_covered_20", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 20, 24)))),
        Proof("count3_covered_24", "MehrdadSixBases.count3_covered_24", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 24, 28)))),
        Proof("count3_covered_28", "MehrdadSixBases.count3_covered_28", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 28, 32)))),
        Proof("count3_covered_32", "MehrdadSixBases.count3_covered_32", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 32, 34)))),
        Proof("count3_covered", "MehrdadSixBases.count3_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(3, 33, "rows3", 0, 34)))),
        Proof("base3", "MehrdadSixBases.base3", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(3), Thin, Num(33))))),
        Proof("dirs4_eq", "MehrdadSixBases.dirs4_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Num(4), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("dirs4"))))),
        Proof("gens4_eq", "MehrdadSixBases.gens4_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Num(4), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("gens4"))))),
        Proof("facets4_0", "MehrdadSixBases.facets4_0", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 0, 1, -1, 0, 0, 1, 0, 66)))),
        Proof("facets4_1", "MehrdadSixBases.facets4_1", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, -4, 4, 1, 299, -4, -1, -31)))),
        Proof("facets4_2", "MehrdadSixBases.facets4_2", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, -3, 3, 1, 234, -3, -1, -30)))),
        Proof("facets4_3", "MehrdadSixBases.facets4_3", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, -2, 2, 1, 170, -2, -1, -28)))),
        Proof("facets4_4", "MehrdadSixBases.facets4_4", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, -1, 1, 1, 110, -1, -1, -22)))),
        Proof("facets4_5", "MehrdadSixBases.facets4_5", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, 0, 0, 1, 66, 0, -1, 0)))),
        Proof("facets4_6", "MehrdadSixBases.facets4_6", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, 1, -1, 1, 44, 1, -1, 44)))),
        Proof("facets4_7", "MehrdadSixBases.facets4_7", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, 2, -2, 1, 38, 2, -1, 104)))),
        Proof("facets4_8", "MehrdadSixBases.facets4_8", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, 3, -3, 1, 36, 3, -1, 168)))),
        Proof("facets4_9", "MehrdadSixBases.facets4_9", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 1, 4, -4, 1, 35, 4, -1, 233)))),
        Proof("facets4_10", "MehrdadSixBases.facets4_10", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 2, -3, 3, 2, 278, -3, -2, -52)))),
        Proof("facets4_11", "MehrdadSixBases.facets4_11", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 2, -1, 1, 2, 170, -1, -2, -28)))),
        Proof("facets4_12", "MehrdadSixBases.facets4_12", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 2, 1, -1, 2, 104, 1, -2, 38)))),
        Proof("facets4_13", "MehrdadSixBases.facets4_13", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 2, 3, -3, 2, 80, 3, -2, 146)))),
        Proof("facets4_14", "MehrdadSixBases.facets4_14", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, -4, 4, 3, 387, -4, -3, -75)))),
        Proof("facets4_15", "MehrdadSixBases.facets4_15", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, -2, 2, 3, 278, -2, -3, -52)))),
        Proof("facets4_16", "MehrdadSixBases.facets4_16", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, -1, 1, 3, 234, -1, -3, -30)))),
        Proof("facets4_17", "MehrdadSixBases.facets4_17", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, 1, -1, 3, 168, 1, -3, 36)))),
        Proof("facets4_18", "MehrdadSixBases.facets4_18", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, 2, -2, 3, 146, 2, -3, 80)))),
        Proof("facets4_19", "MehrdadSixBases.facets4_19", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 3, 4, -4, 3, 123, 4, -3, 189)))),
        Proof("facets4_20", "MehrdadSixBases.facets4_20", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 4, -3, 3, 4, 387, -3, -4, -75)))),
        Proof("facets4_21", "MehrdadSixBases.facets4_21", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 4, -1, 1, 4, 299, -1, -4, -31)))),
        Proof("facets4_22", "MehrdadSixBases.facets4_22", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 4, 1, -1, 4, 233, 1, -4, 35)))),
        Proof("facets4_23", "MehrdadSixBases.facets4_23", StatementSource.FromAuthor(Disp(FacetPairIs("gens4", 4, 3, -3, 4, 189, 3, -4, 123)))),
        Proof("facets4_eq", "MehrdadSixBases.facets4_eq", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Num(4), Thin, Num(66), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("explicit4"))))),
        Proof("rows4_covered_0", "MehrdadSixBases.rows4_covered_0", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 0, 4)))),
        Proof("rows4_covered_4", "MehrdadSixBases.rows4_covered_4", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 4, 8)))),
        Proof("rows4_covered_8", "MehrdadSixBases.rows4_covered_8", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 8, 12)))),
        Proof("rows4_covered_12", "MehrdadSixBases.rows4_covered_12", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 12, 16)))),
        Proof("rows4_covered_16", "MehrdadSixBases.rows4_covered_16", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 16, 20)))),
        Proof("rows4_covered_20", "MehrdadSixBases.rows4_covered_20", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 20, 24)))),
        Proof("rows4_covered_24", "MehrdadSixBases.rows4_covered_24", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 24, 28)))),
        Proof("rows4_covered_28", "MehrdadSixBases.rows4_covered_28", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 28, 32)))),
        Proof("rows4_covered_32", "MehrdadSixBases.rows4_covered_32", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 32, 36)))),
        Proof("rows4_covered_36", "MehrdadSixBases.rows4_covered_36", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 36, 40)))),
        Proof("rows4_covered_40", "MehrdadSixBases.rows4_covered_40", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 40, 44)))),
        Proof("rows4_covered_44", "MehrdadSixBases.rows4_covered_44", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 44, 48)))),
        Proof("rows4_covered_48", "MehrdadSixBases.rows4_covered_48", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 48, 52)))),
        Proof("rows4_covered_52", "MehrdadSixBases.rows4_covered_52", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 52, 56)))),
        Proof("rows4_covered_56", "MehrdadSixBases.rows4_covered_56", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 56, 60)))),
        Proof("rows4_covered_60", "MehrdadSixBases.rows4_covered_60", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 60, 64)))),
        Proof("rows4_covered_64", "MehrdadSixBases.rows4_covered_64", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 64, 67)))),
        Proof("rows4_covered", "MehrdadSixBases.rows4_covered", StatementSource.FromAuthor(Disp(RowsAgreeOn(4, 66, "rows4", 0, 67)))),
        Proof("count4_covered_0", "MehrdadSixBases.count4_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 0, 4)))),
        Proof("count4_covered_4", "MehrdadSixBases.count4_covered_4", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 4, 8)))),
        Proof("count4_covered_8", "MehrdadSixBases.count4_covered_8", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 8, 12)))),
        Proof("count4_covered_12", "MehrdadSixBases.count4_covered_12", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 12, 16)))),
        Proof("count4_covered_16", "MehrdadSixBases.count4_covered_16", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 16, 20)))),
        Proof("count4_covered_20", "MehrdadSixBases.count4_covered_20", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 20, 24)))),
        Proof("count4_covered_24", "MehrdadSixBases.count4_covered_24", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 24, 28)))),
        Proof("count4_covered_28", "MehrdadSixBases.count4_covered_28", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 28, 32)))),
        Proof("count4_covered_32", "MehrdadSixBases.count4_covered_32", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 32, 36)))),
        Proof("count4_covered_36", "MehrdadSixBases.count4_covered_36", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 36, 40)))),
        Proof("count4_covered_40", "MehrdadSixBases.count4_covered_40", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 40, 44)))),
        Proof("count4_covered_44", "MehrdadSixBases.count4_covered_44", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 44, 48)))),
        Proof("count4_covered_48", "MehrdadSixBases.count4_covered_48", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 48, 52)))),
        Proof("count4_covered_52", "MehrdadSixBases.count4_covered_52", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 52, 56)))),
        Proof("count4_covered_56", "MehrdadSixBases.count4_covered_56", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 56, 60)))),
        Proof("count4_covered_60", "MehrdadSixBases.count4_covered_60", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 60, 64)))),
        Proof("count4_covered_64", "MehrdadSixBases.count4_covered_64", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 64, 67)))),
        Proof("count4_covered", "MehrdadSixBases.count4_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(4, 66, "rows4", 0, 67)))),
        Proof("base4", "MehrdadSixBases.base4", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(4), Thin, Num(66)))))
    ];
}
