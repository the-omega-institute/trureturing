using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Oscillation;

internal sealed class MontgomeryCauchyLocalizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit-window counts control the Cauchy energy outside the Montgomery cutoff.",
        H("Exterior Cauchy energy at a positive ordinate cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("cauchy-cutoff-exterior-energy"),
                DeclarationHandle.Create(Owner + ".cauchy_cutoff_exterior_energy"),
                H("Exterior energy of a finite density sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(Paragraph(Text(
                    "Take a positive spectrum with cumulative multiplicity N. Assume A ≥ 1 and "
                    + "N(t + 1) − N(t) ≤ A log(t + 3) for every real t ≥ 0. This counts (t,t + 1]. "
                    + "For every real T ≥ 0 and complex coefficients bounded in norm by "
                    + "the corresponding multiplicities, use all ordinates in (0,T]. "
                    + "At each exterior distance d, group the kernel centers in "
                    + "unit bins starting from that endpoint. The mass in each bin is bounded by "
                    + "a constant times log(T + 3). Consecutive reciprocal differences majorize "
                    + "the inverse-square kernel and telescope to a constant divided by 1 + d. "
                    + "Squaring and integrating bounds the exterior energy by 2(4A/π)² log(T + 3)². "
                    + "This bound holds simultaneously for every coefficient family with magnitudes "
                    + "bounded by the multiplicities, including a center exactly at T."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("montgomery-sub-cauchy-cutoff-energy"),
                DeclarationHandle.Create(Owner + ".montgomery_sub_cauchy_cutoff_energy"),
                H("The error in replacing pair energy by an interior integral"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("For each real T > 1 and real y, use the multiplicity times the phase "
                        + "exp(i y γ) as the coefficient of the density 1/(π(1 + (t − γ)²)). "
                        + "The whole-line squared norm times 2π is the Lorentz pair sum. "
                        + "It equals the normalized Montgomery value at α = y/log(T) multiplied "
                        + "by T log(T)/(2π). Its difference from 2π times the energy on [0,T] "
                        + "equals 2π times the exterior energy. This difference lies between zero "
                        + "and 2π times 2(4A/π)² log(T + 3)²."),
                        Ref("D5/S3/Fourier/Concentration/CauchyPairEnergy"),
                        Ref("D5/S3/Analytic/Oscillation/MontgomeryWindow")),
                    Paragraph(Text("For classical zeta zeros, the frozen riemannHypothesis theorem in D5.S3.Zeros.GRH gives "
                        + "the real Cauchy denominator and the canonical local count supplies the "
                        + "unit-window hypothesis. The estimate concerns the inclusive finite cutoff. "
                        + "Replacing the interior integrand by the sum over all signed ordinates and "
                        + "estimating the resulting explicit formula require additional bounds."),
                        Ref("D5/S3/Zeros/GRH"), Ref("D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount"))),
                DescribeRole.Theorem))));
}
