using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class ThreeBandProbePositivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/ThreeBandProbePositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A generator supported in an interval shorter than one period gives sharp relative bounds for every finite probe tuple.",
        H("Finite positivity of three-band autocorrelation probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-band-autocorrelation-gram"),
                DeclarationHandle.Create(Prefix + "bandGram"),
                H("The normalized three-band matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a complex generator u, form the autocorrelation at the column position minus the row position. Add the autocorrelation at that lag minus L with coefficient r times the phase, and at the lag plus L with the conjugate coefficient. Divide by the integral of the squared modulus of u."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("three-band-finite-positive-threshold"),
                DeclarationHandle.Create(Prefix + "relative_gram_sharp"),
                H("Sharp relative bounds and the finite positivity threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a positive band separation L, a nonzero square-integrable generator essentially supported in an interval of width less than L, and side coefficients of modulus r with conjugate phases. For any tuple of at least two real probes, let c be the cosine of pi divided by one plus the probe count. The three-band matrix lies between 1 minus 2rc and 1 plus 2rc times the central-band Gram matrix, in positive semidefinite order. At consecutive multiples of L starting from zero, nonzero vectors attain both factors. All real probe tuples of that size give positive semidefinite matrices exactly when r is at most the reciprocal of 2c.")),
                    Paragraph(Text("On each orbit modulo L, the translate belonging to an individual probe contributes at most one location. The sum of the translates has at most as many nonzero locations as probes. Sorting these locations carries every pair of adjacent occupied lattice sites to consecutive positions and introduces only nonnegative products in the bound for the absolute shifted pairing. The finite Dirichlet path inequality therefore controls that pairing by the squared norm with constant c. Integrating the inequality over one period yields the relative bounds.")),
                    Paragraph(Text("On the period lattice the central Gram matrix is the identity, and the three-band matrix is tridiagonal. A diagonal unitary change of coordinates removes the phase. The first Dirichlet sine vector and its alternating-sign version attain the two endpoint factors. As the number of probes grows, the thresholds decrease to one half. The stationary determinantal point-process interpretation requires the occupation density to lie between zero and one almost everywhere, with a locally trace-class kernel."))),
                DescribeRole.Theorem))));
}
