using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class MultibandCriticalSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded integer tests characterize finite multiband positivity through the critical support width.",
        H("The sharp support width for finite multiband probe reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("all-probes-possemidef-iff-bounded-patterns-at-critical-width"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/MultibandCriticalSupport.all_probes_posSemidef_iff_bounded_patterns_at_critical_width"),
                H("The finite-probe criterion at the critical width"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a complex square-integrable generator have positive squared norm " +
                        "and almost-everywhere support in an interval of width w. For a spacing " +
                        "L > 0 with w ≤ L, take conjugate-symmetric coefficients supported at " +
                        "the integers from −q through q. The normalized multiband Gram matrix is " +
                        "positive semidefinite at all real n-probe tuples if and only if the " +
                        "coefficient matrix is positive semidefinite at all increasing integer " +
                        "n-tuples starting at zero with consecutive gaps at most q+1. This " +
                        "holds for every n > 0 and permits repeated real probes.")),
                    Paragraph(Text(
                        "Autocorrelation is continuous by continuity of translation on L² and " +
                        "the Hilbert inner product. For any nonzero integer d, the correlation " +
                        "at dL vanishes by approaching L with larger spacings s, where the " +
                        "strict support bound gives zero at ds. Consequently a lattice Gram " +
                        "matrix at spacing L is exactly the corresponding coefficient matrix. " +
                        "Conversely the integer test is independent of the spacing. It gives " +
                        "positive semidefinite Gram matrices for every larger spacing and each " +
                        "fixed probe tuple. Closedness of positive semidefiniteness gives the " +
                        "result at L."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bounded-pattern-test-fails-above-spacing"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/MultibandCriticalSupport.bounded_pattern_test_fails_above_spacing"),
                H("A two-probe obstruction above the spacing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each L > 0 and w > L, there is a positive-norm square-integrable " +
                        "generator supported almost everywhere in [0,w] and a conjugate-symmetric " +
                        "radius-one coefficient sequence with central coefficient 1. All bounded " +
                        "integer two-site sections are positive semidefinite, and a real " +
                        "two-probe Gram matrix fails positive semidefiniteness.")),
                    Paragraph(Text(
                        "Choose 0 < d < L with L+d ≤ w. Take one box pulse on (0,d] and " +
                        "subtract its translate by L. Its squared norm is 2d, its correlations " +
                        "at ±L are −d, and the correlations at ±2L vanish. With all three " +
                        "band coefficients equal to 1, the kernel is zero at zero and equals " +
                        "1/2 at ±L. The normalized integer two-site tests are the all-ones " +
                        "matrix at gap one and the identity at gap two. The actual probes " +
                        "(0,L) instead give a quadratic form of −1 at (1,−1). This establishes " +
                        "the sharp uniform bound on support width for the finite-probe criterion."))),
                DescribeRole.Theorem))));
}
