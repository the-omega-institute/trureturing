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
                        + "1/4 + ir/2 minus log π.")),
                    Paragraph(Text("Fourier inversion at zero gives 1/x for the integral of the "
                        + "Fourier transform of the shifted test with measure dr/(2π). "
                        + "Subtracting the local value centers the integrand at t.")),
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
