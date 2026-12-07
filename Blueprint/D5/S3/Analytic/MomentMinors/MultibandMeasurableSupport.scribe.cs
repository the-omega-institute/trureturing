using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class MultibandMeasurableSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Null period overlaps characterize when bounded integer sections detect finite multiband Gram positivity.",
        H("Measurable supports for finite multiband probe reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-bounded-patterns-iff-null-period-overlaps"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/MultibandMeasurableSupport.uniform_bounded_patterns_iff_null_period_overlaps"),
                H("The support criterion for uniform finite-probe reduction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix L > 0 and a Lebesgue-measurable set S. The bounded integer " +
                        "section criterion holds for every positive-norm complex L² generator " +
                        "vanishing almost everywhere outside S, every positive probe count n, " +
                        "and every conjugate-symmetric coefficient sequence supported in the " +
                        "integer band of radius q, for every q ≥ 0, exactly when " +
                        "S ∩ (S − kL) has measure zero for each nonzero integer k. The criterion " +
                        "equates positivity of all real n-probe Gram matrices with positivity " +
                        "of the sections at strictly increasing integer n-tuples starting at zero " +
                        "and with consecutive gaps at most q+1.")),
                    Paragraph(Text(
                        "Under the null-overlap condition, the squared norm is the only " +
                        "possibly nonzero autocorrelation at integer multiples of L. The Gram " +
                        "matrix at lattice probes therefore equals the coefficient section. For " +
                        "arbitrary real probes, almost every period orbit meets the support of " +
                        "each translated generator in at most one site. The weighted sum of n " +
                        "translated generators has at most n occupied sites on such an orbit. " +
                        "The quadratic form on those sites uses the transpose of a coefficient " +
                        "section. Transposition preserves positive semidefiniteness, and the " +
                        "bounded-gap tests control every section with at most n sites. " +
                        "The product of each pair of translated L² functions is integrable, " +
                        "and the sum of the integrals of the absolute density over all period " +
                        "translates is finite. Integrating the finite-section forms over a " +
                        "fundamental interval gives the real-probe positivity.")),
                    Paragraph(Text(
                        "If an overlap has positive measure, translation allows the overlap " +
                        "to be taken at a positive shift h = qL. Choose a measurable subset E of " +
                        "the overlap, up to a null set, with finite positive measure and contained " +
                        "in an interval shorter than h. The generator given by the indicator of " +
                        "E minus the indicator of E+h has squared norm twice the measure of E. " +
                        "Its correlations at ±h are minus the measure of E and vanish at ±2h. " +
                        "Choose coefficients 1 at 0 and ±q and zero elsewhere. Every increasing " +
                        "two-site integer section has diagonal 1 and off-diagonal entry 1 at " +
                        "gap q or 0 at any other gap, so it is positive semidefinite. At real " +
                        "probes (0,h) the Gram matrix has diagonal 0 and off-diagonal entry 1/2. " +
                        "Its quadratic form at (1,−1) is −1. The choice of q from the overlap " +
                        "establishes necessity for a criterion uniform over the band radius."))),
                DescribeRole.Theorem))));
}
