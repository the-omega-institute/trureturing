using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class MontgomeryPoleReflectionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two contributions to the full Montgomery formula attain their norm bounds at zero height.",
        H("The Montgomery poles and reflected prime series"),
        Blocks(
            Describe.Lean(DescribeId.Create("pole-pair-bound"),
                DeclarationHandle.Create(Owner + ".pole_pair_bound"),
                H("An attained envelope for the pole pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("For real t and x ≥ 1, let h be the paper Fourier transform "
                        + "of the shifted exponential test. The norm of h(i/2) + h(−i/2) "
                        + "is at most 2(√x + 1/√x)/(t² + 3/4). Equality holds at t = 0.")),
                    Paragraph(Text("Translation and modulation reduce the transform on the closed "
                        + "half-strip to the tilted exponential integral from ExponentialStripSampling. The denominators at "
                        + "the two poles are t² + 3/4 ∓ it. Their common real part gives the "
                        + "lower bound on their moduli. The numerators have amplitudes 2/√x and 2√x, "
                        + "with a common oscillatory factor of unit modulus. "
                        + "At zero height both values are positive reals, with denominator 3/4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflected-prime-bound"),
                DeclarationHandle.Create(Owner + ".reflected_prime_bound"),
                H("The attained bound for the reflected prime series"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("For real t and x ≥ 1 the norm of the full reflected prime "
                        + "series is at most Re(−ζ′(3/2)/ζ(3/2))/x. The series has coefficient "
                        + "Λ(n)/(x n√n) and phase exp(it log n) for n ≥ 1. "
                        + "At t = 0 the norm equals the bound.")),
                    Paragraph(Text("The phases have unit modulus, and the coefficients are "
                        + "nonnegative. At zero height all coefficients have the same phase. "
                        + "The identity n^(3/2) = n√n identifies the coefficient sum with "
                        + "the von Mangoldt Dirichlet series at 3/2 divided by x. "
                        + "The logarithmic derivative formula gives the value of the unscaled "
                        + "series. The term with index zero vanishes.")),
                    Paragraph(Text("The pole and reflected prime bounds control two terms of "
                        + "the full explicit formula, which "
                        + "subtracts the reflected prime series. The complete mean-square asymptotic also requires "
                        + "the forward prime and Gamma terms and control of the cross terms."))),
                DescribeRole.Theorem))));
}
