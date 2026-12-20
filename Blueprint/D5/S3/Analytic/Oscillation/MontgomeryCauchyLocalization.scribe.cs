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
                    "Use a positive spectrum with multiplicity bounded by a logarithm in each unit "
                    + "window. At every distance d from either endpoint, group the kernel centers in "
                    + "unit bins starting from that endpoint. The mass in each bin is bounded by "
                    + "a constant times log(T + 3). Consecutive reciprocal differences majorize "
                    + "the inverse-square kernel and telescope to a constant divided by 1 + d. "
                    + "Squaring and integrating gives an exterior bound of order log(T + 3)². "
                    + "This bound holds simultaneously for every coefficient family with magnitudes "
                    + "bounded by the multiplicities, including a center exactly at T."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("montgomery-sub-cauchy-cutoff-energy"),
                DeclarationHandle.Create(Owner + ".montgomery_sub_cauchy_cutoff_energy"),
                H("The error in replacing pair energy by an interior integral"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("Choose each coefficient as its multiplicity times the phase "
                        + "exp(i y γ). The whole-line squared norm times 2π is the unnormalized "
                        + "Lorentz pair sum. Its difference from 2π times the energy on [0,T] "
                        + "lies between zero and a constant times log(T + 3)²."),
                        Ref("D5/S3/Fourier/Concentration/CauchyPairEnergy"),
                        Ref("D5/S3/Analytic/Oscillation/MontgomeryWindow")),
                    Paragraph(Text("For classical zeta zeros, the frozen critical-line theorem gives "
                        + "the real Cauchy denominator and the canonical local count supplies the "
                        + "unit-window hypothesis. The estimate concerns the inclusive finite cutoff. "
                        + "Replacing the interior integrand by the sum over all signed ordinates and "
                        + "estimating the resulting explicit formula require additional bounds."),
                        Ref("D5/S3/Zeros/GRH"), Ref("D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount"))),
                DescribeRole.Theorem))));
}
