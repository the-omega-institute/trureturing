using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class MontgomeryGammaRemainderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Montgomery Gamma integral has a uniform centered remainder.",
        H("Local value of the digamma multiplier"),
        Blocks(
            Describe.Lean(DescribeId.Create("montgomery-gamma-remainder"),
                DeclarationHandle.Create(Owner + ".centered_gamma_integral_bound"),
                H("Uniform remainder for the Gamma integral"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("For every scale x ≥ 1 and real height t, the Gamma term in "
                        + "the Montgomery formula differs from g(t)/x by at most one absolute "
                        + "constant, where g(r) is the real part of the digamma function at "
                        + "1/4 + ir/2 minus log π. The bound is the integral over the real "
                        + "line of (8 + log(1 + 2|u|))/(1 + u²), divided by π.")),
                    Paragraph(Text("With measure dr/(2π), Fourier inversion gives the value of "
                        + "the test at zero, exp(−|log x|). The scale assumption x ≥ 1 gives "
                        + "1/x, including x = 1. For 0 < x < 1 the value instead equals x. "
                        + "Subtracting the local value divided by x centers the integrand at t "
                        + "in the stated scale range.")),
                    Paragraph(Text("The Binet bound gives a uniform error at most 4 when the "
                        + "real digamma value is replaced by the log of the argument norm. "
                        + "The triangle inequality bounds the ratios of those norms by "
                        + "1 + 2|r − t|, in either direction. The resulting increment estimate "
                        + "times the exact Cauchy envelope is integrable after translating by t."),
                        Ref("D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula")),
                    Paragraph(Text("The estimate controls the Gamma summand of the explicit "
                        + "formula uniformly in x and t. The pole evaluations, reflected "
                        + "prime term and full energy asymptotic involve further estimates."))),
                DescribeRole.Theorem))));
}
