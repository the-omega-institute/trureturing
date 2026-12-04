using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class RadiusSixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSix.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The radius-six neighborhood certificate.",
        H("The radius-six neighborhood certificate"),
        Blocks(
            Paragraph(Text("At n=6 and width 192, the count checks cover every row y=0 through 192 using the verified interval "
                + "pairs. The closed radius-6 neighborhoods of the finite shell contain at least Q(6)=85 sites.")),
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

    private static Formula CountsHoldOn(int radius, int width, string rows, int lower, int upper) =>
        Seq(CertificateName("OnRows"), Thin, Open, Name("fun"), Thin, Id("j"), Thin, Eq, Gt, Thin,
            CertificateName("checkRow"), Thin, Num(radius), Thin, Open, CertificateName("tableRow"),
            Thin, Num(width), Thin, CertificateName(rows), Close, Thin, Cast, Id("j"), Thin, Eq, Thin,
            Name("true"), Close, Thin, Num(lower), Thin, Num(upper));
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("count6_covered_0", "MehrdadSixBases.count6_covered_0", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 0, 2)))),
        Proof("count6_covered_2", "MehrdadSixBases.count6_covered_2", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 2, 4)))),
        Proof("count6_covered_4", "MehrdadSixBases.count6_covered_4", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 4, 6)))),
        Proof("count6_covered_6", "MehrdadSixBases.count6_covered_6", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 6, 8)))),
        Proof("count6_covered_8", "MehrdadSixBases.count6_covered_8", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 8, 10)))),
        Proof("count6_covered_10", "MehrdadSixBases.count6_covered_10", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 10, 12)))),
        Proof("count6_covered_12", "MehrdadSixBases.count6_covered_12", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 12, 14)))),
        Proof("count6_covered_14", "MehrdadSixBases.count6_covered_14", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 14, 16)))),
        Proof("count6_covered_16", "MehrdadSixBases.count6_covered_16", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 16, 18)))),
        Proof("count6_covered_18", "MehrdadSixBases.count6_covered_18", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 18, 20)))),
        Proof("count6_covered_20", "MehrdadSixBases.count6_covered_20", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 20, 22)))),
        Proof("count6_covered_22", "MehrdadSixBases.count6_covered_22", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 22, 24)))),
        Proof("count6_covered_24", "MehrdadSixBases.count6_covered_24", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 24, 26)))),
        Proof("count6_covered_26", "MehrdadSixBases.count6_covered_26", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 26, 28)))),
        Proof("count6_covered_28", "MehrdadSixBases.count6_covered_28", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 28, 30)))),
        Proof("count6_covered_30", "MehrdadSixBases.count6_covered_30", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 30, 32)))),
        Proof("count6_covered_32", "MehrdadSixBases.count6_covered_32", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 32, 34)))),
        Proof("count6_covered_34", "MehrdadSixBases.count6_covered_34", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 34, 36)))),
        Proof("count6_covered_36", "MehrdadSixBases.count6_covered_36", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 36, 38)))),
        Proof("count6_covered_38", "MehrdadSixBases.count6_covered_38", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 38, 40)))),
        Proof("count6_covered_40", "MehrdadSixBases.count6_covered_40", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 40, 42)))),
        Proof("count6_covered_42", "MehrdadSixBases.count6_covered_42", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 42, 44)))),
        Proof("count6_covered_44", "MehrdadSixBases.count6_covered_44", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 44, 46)))),
        Proof("count6_covered_46", "MehrdadSixBases.count6_covered_46", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 46, 48)))),
        Proof("count6_covered_48", "MehrdadSixBases.count6_covered_48", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 48, 50)))),
        Proof("count6_covered_50", "MehrdadSixBases.count6_covered_50", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 50, 52)))),
        Proof("count6_covered_52", "MehrdadSixBases.count6_covered_52", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 52, 54)))),
        Proof("count6_covered_54", "MehrdadSixBases.count6_covered_54", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 54, 56)))),
        Proof("count6_covered_56", "MehrdadSixBases.count6_covered_56", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 56, 58)))),
        Proof("count6_covered_58", "MehrdadSixBases.count6_covered_58", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 58, 60)))),
        Proof("count6_covered_60", "MehrdadSixBases.count6_covered_60", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 60, 62)))),
        Proof("count6_covered_62", "MehrdadSixBases.count6_covered_62", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 62, 64)))),
        Proof("count6_covered_64", "MehrdadSixBases.count6_covered_64", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 64, 66)))),
        Proof("count6_covered_66", "MehrdadSixBases.count6_covered_66", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 66, 68)))),
        Proof("count6_covered_68", "MehrdadSixBases.count6_covered_68", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 68, 70)))),
        Proof("count6_covered_70", "MehrdadSixBases.count6_covered_70", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 70, 72)))),
        Proof("count6_covered_72", "MehrdadSixBases.count6_covered_72", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 72, 74)))),
        Proof("count6_covered_74", "MehrdadSixBases.count6_covered_74", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 74, 76)))),
        Proof("count6_covered_76", "MehrdadSixBases.count6_covered_76", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 76, 78)))),
        Proof("count6_covered_78", "MehrdadSixBases.count6_covered_78", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 78, 80)))),
        Proof("count6_covered_80", "MehrdadSixBases.count6_covered_80", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 80, 82)))),
        Proof("count6_covered_82", "MehrdadSixBases.count6_covered_82", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 82, 84)))),
        Proof("count6_covered_84", "MehrdadSixBases.count6_covered_84", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 84, 86)))),
        Proof("count6_covered_86", "MehrdadSixBases.count6_covered_86", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 86, 88)))),
        Proof("count6_covered_88", "MehrdadSixBases.count6_covered_88", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 88, 90)))),
        Proof("count6_covered_90", "MehrdadSixBases.count6_covered_90", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 90, 92)))),
        Proof("count6_covered_92", "MehrdadSixBases.count6_covered_92", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 92, 94)))),
        Proof("count6_covered_94", "MehrdadSixBases.count6_covered_94", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 94, 96)))),
        Proof("count6_covered_96", "MehrdadSixBases.count6_covered_96", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 96, 98)))),
        Proof("count6_covered_98", "MehrdadSixBases.count6_covered_98", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 98, 100)))),
        Proof("count6_covered_100", "MehrdadSixBases.count6_covered_100", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 100, 102)))),
        Proof("count6_covered_102", "MehrdadSixBases.count6_covered_102", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 102, 104)))),
        Proof("count6_covered_104", "MehrdadSixBases.count6_covered_104", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 104, 106)))),
        Proof("count6_covered_106", "MehrdadSixBases.count6_covered_106", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 106, 108)))),
        Proof("count6_covered_108", "MehrdadSixBases.count6_covered_108", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 108, 110)))),
        Proof("count6_covered_110", "MehrdadSixBases.count6_covered_110", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 110, 112)))),
        Proof("count6_covered_112", "MehrdadSixBases.count6_covered_112", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 112, 114)))),
        Proof("count6_covered_114", "MehrdadSixBases.count6_covered_114", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 114, 116)))),
        Proof("count6_covered_116", "MehrdadSixBases.count6_covered_116", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 116, 118)))),
        Proof("count6_covered_118", "MehrdadSixBases.count6_covered_118", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 118, 120)))),
        Proof("count6_covered_120", "MehrdadSixBases.count6_covered_120", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 120, 122)))),
        Proof("count6_covered_122", "MehrdadSixBases.count6_covered_122", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 122, 124)))),
        Proof("count6_covered_124", "MehrdadSixBases.count6_covered_124", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 124, 126)))),
        Proof("count6_covered_126", "MehrdadSixBases.count6_covered_126", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 126, 128)))),
        Proof("count6_covered_128", "MehrdadSixBases.count6_covered_128", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 128, 130)))),
        Proof("count6_covered_130", "MehrdadSixBases.count6_covered_130", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 130, 132)))),
        Proof("count6_covered_132", "MehrdadSixBases.count6_covered_132", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 132, 134)))),
        Proof("count6_covered_134", "MehrdadSixBases.count6_covered_134", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 134, 136)))),
        Proof("count6_covered_136", "MehrdadSixBases.count6_covered_136", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 136, 138)))),
        Proof("count6_covered_138", "MehrdadSixBases.count6_covered_138", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 138, 140)))),
        Proof("count6_covered_140", "MehrdadSixBases.count6_covered_140", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 140, 142)))),
        Proof("count6_covered_142", "MehrdadSixBases.count6_covered_142", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 142, 144)))),
        Proof("count6_covered_144", "MehrdadSixBases.count6_covered_144", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 144, 146)))),
        Proof("count6_covered_146", "MehrdadSixBases.count6_covered_146", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 146, 148)))),
        Proof("count6_covered_148", "MehrdadSixBases.count6_covered_148", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 148, 150)))),
        Proof("count6_covered_150", "MehrdadSixBases.count6_covered_150", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 150, 152)))),
        Proof("count6_covered_152", "MehrdadSixBases.count6_covered_152", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 152, 154)))),
        Proof("count6_covered_154", "MehrdadSixBases.count6_covered_154", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 154, 156)))),
        Proof("count6_covered_156", "MehrdadSixBases.count6_covered_156", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 156, 158)))),
        Proof("count6_covered_158", "MehrdadSixBases.count6_covered_158", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 158, 160)))),
        Proof("count6_covered_160", "MehrdadSixBases.count6_covered_160", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 160, 162)))),
        Proof("count6_covered_162", "MehrdadSixBases.count6_covered_162", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 162, 164)))),
        Proof("count6_covered_164", "MehrdadSixBases.count6_covered_164", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 164, 166)))),
        Proof("count6_covered_166", "MehrdadSixBases.count6_covered_166", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 166, 168)))),
        Proof("count6_covered_168", "MehrdadSixBases.count6_covered_168", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 168, 170)))),
        Proof("count6_covered_170", "MehrdadSixBases.count6_covered_170", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 170, 172)))),
        Proof("count6_covered_172", "MehrdadSixBases.count6_covered_172", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 172, 174)))),
        Proof("count6_covered_174", "MehrdadSixBases.count6_covered_174", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 174, 176)))),
        Proof("count6_covered_176", "MehrdadSixBases.count6_covered_176", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 176, 178)))),
        Proof("count6_covered_178", "MehrdadSixBases.count6_covered_178", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 178, 180)))),
        Proof("count6_covered_180", "MehrdadSixBases.count6_covered_180", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 180, 182)))),
        Proof("count6_covered_182", "MehrdadSixBases.count6_covered_182", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 182, 184)))),
        Proof("count6_covered_184", "MehrdadSixBases.count6_covered_184", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 184, 186)))),
        Proof("count6_covered_186", "MehrdadSixBases.count6_covered_186", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 186, 188)))),
        Proof("count6_covered_188", "MehrdadSixBases.count6_covered_188", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 188, 190)))),
        Proof("count6_covered_190", "MehrdadSixBases.count6_covered_190", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 190, 192)))),
        Proof("count6_covered_192", "MehrdadSixBases.count6_covered_192", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 192, 193)))),
        Proof("count6_covered", "MehrdadSixBases.count6_covered", StatementSource.FromAuthor(Disp(CountsHoldOn(6, 192, "rows6", 0, 193)))),
        Proof("base6", "MehrdadSixBases.base6", StatementSource.FromAuthor(Disp(
            Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Num(6), Thin, Num(192)))))
    ];
}
