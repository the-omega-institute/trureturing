using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class MultibandSymbolLowerBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite probe positivity bounds the negative part of the multiband symbol.",
        H("A finite-probe lower bound for the multiband symbol"),
        Blocks(Describe.Lean(
            DescribeId.Create("multiband-symbol-lower-bound"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/MomentMinors/MultibandSymbolLowerBound.symbol_lower_of_all_probes"),
            H("A quadratic bound in the inverse probe count"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a positive band period L and a square-integrable generator of positive squared "
                    + "norm, essentially supported in an interval shorter than L. The kernel is the band "
                    + "sum of shifts by multiples of L of the autocorrelation divided by that squared norm. "
                    + "The band radius q is smaller than the probe count n. The negative coefficients are "
                    + "conjugates of the positive ones, and the coefficients outside the band vanish. If "
                    + "every real n-probe Gram matrix is positive semidefinite, the real part of the "
                    + "sum of a_j z^j over offsets from minus q to q is bounded below at every unit z by "
                    + "−2(1 − cos(π/(n+1))) times the sum of j² times the modulus of the jth coefficient "
                    + "over the positive band indices.")),
                Paragraph(Text(
                    "Take the consecutive lattice section and test with a normalized sine vector "
                    + "modulated by the phase at each site. Pad the sine vector with n zeros in a cyclic "
                    + "space of size 2n. The inner product with its unit shift is cos(π/(n+1)). The "
                    + "triangle inequality along j unit shifts bounds the squared displacement by j² "
                    + "times the first-shift squared displacement. The two vectors are unit vectors, "
                    + "so the squared displacement is twice the inner-product deficit. For j<n the "
                    + "padded shift gives the ordinary zero-extended lag pairing.")),
                Paragraph(Text(
                    "Pair conjugate entries in the lattice quadratic form and regroup the upper "
                    + "triangle by its integer lag. This gives nonnegativity of the symbol weighted "
                    + "by the lag pairings, with the central coefficient unchanged. Each deficit is "
                    + "nonnegative, and the modulus bound for each complex coefficient controls the "
                    + "error of removing its weight. For a fixed finite band, the error tends to zero "
                    + "as n increases. A stationary determinantal point process also needs an "
                    + "occupation upper bound and local trace-class evidence.")),
                Paragraph(Text(
                    "At n = 2 and q = 1 with central coefficient one and both side coefficients minus one, "
                    + "the two lattice gap tests give a rank-one positive semidefinite matrix and the identity. "
                    + "At the unit phase z = 1, the full symbol and the lower bound are both minus one."))),
            DescribeRole.Theorem))));
}
