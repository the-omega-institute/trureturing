using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class PositiveLogMellinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive-ray logarithmic profile has a Mellin transform on the open unit strip.",
        H("Mellin transform of the positive-ray logarithm"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-ray-logarithm-mellin-transform"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Asymptotics/PositiveLogMellin.hasMellin_log_one_add_div"),
                H("Absolute convergence and the sine formula"),
                StatementSource.FromAuthor(TheoremFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a positive real scale a, use the complex cast of the real profile "
                            + "log(1 + a/u) on u > 0. HasMellin asserts both absolute convergence "
                            + "of the weighted integral and its stated value.")),
                    Paragraph(Text(
                        "At unit scale the profile grows at most logarithmically at zero "
                            + "and decays as the reciprocal of u at infinity. These bounds give "
                            + "integrability for real parts strictly between zero and one, "
                            + "and the boundary terms vanish in integration by parts.")),
                    Paragraph(Text(
                        "The resulting reciprocal kernel becomes the beta integral under "
                            + "v = u/(1 + u). Gamma reflection gives the sine denominator, "
                            + "and positive dilation supplies the complex power of a."))),
                DescribeRole.Theorem))));

    private static Formula TheoremFormula()
    {
        Formula a = F.Id("a");
        Formula s = F.Id("s");
        Formula u = F.Id("u");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula complex = Seq(Mathbb, Grp(F.Id("C")));
        Formula realPart = new Formula.Apply(Re, [s]);
        Formula profile = Seq(Open, u, Sp, Mapsto, Sp,
            new Formula.Apply(Log, [Seq(D(1), Sp, Plus, Sp, new Formula.Fraction(a, u))]), Close);
        Formula transform = new Formula.Fraction(
            Seq(Pi, Sp, new Formula.Power(a, s)), Seq(s, new Formula.Apply(Sin, [Seq(Pi, Sp, s)])));
        Formula hasMellin = new Formula.Apply(Seq(Operatorname, Grp(F.Id("HasMellin"))),
            [profile, s, transform]);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, a, Colon, Sp, real, Comma, Sp, s, Colon, Sp, complex, Semi),
            Seq(Grp(), D(0), Sp, Lt, Sp, a, Sp, Land, Sp, D(0), Sp, Lt, Sp, realPart,
                Sp, Lt, Sp, D(1), Sp, Rightarrow),
            Seq(Grp(), hasMellin, Dot),
        ]));
    }
}
