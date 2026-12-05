using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests;

internal sealed class RestrictedZeroTestDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Restricted tests of the integrated explicit formula",
        H("Restricted tests of the integrated explicit formula"),
        Blocks(
            Describe.Lean(DescribeId.Create("archimedean-kernel"),
                DeclarationHandle.Create(Module + ".archimedeanKernel"),
                H("Trivial-zero kernel on the positive log axis"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At positive u the kernel is exp(-u/2)/(exp(2u)-1). It is the sum of the shifted exponential modes indexed by j >= 1. The bound u G(u) <= 1/2 permits integration against tests that vanish at the origin."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-sum-from-integrated-explicit-formula"),
                DeclarationHandle.Create(Module + ".hasSum_cosine_of_integrated_explicit_formula"),
                H("Zero-occurrence cosine sum on the closed gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a real even C^2 test whose topological support lies in [-log 2, log 2] and whose value vanishes at zero, sum the cosine transforms at the ordinates of the actual nontrivial zeros. The occurrence equivalence counts both signs and repeats each zero according to its analytic order. The cosine transforms are absolutely summable. Their sum equals twice the integral of (exp(u/2)-G(u)) times the test over positive u, where the product is integrable.")),
                    Paragraph(Text("The frozen classical riemannHypothesis in D5.S3.Zeros.GRH supplies real part one half for every occurrence. Pair the real part of the normalized integrated zero series with the test's shifted second derivative. Evenness forces the first derivative to vanish at zero. The test and its first derivative vanish on the exterior rays and hence at both endpoints by continuity. Two integrations by parts cancel the reciprocal-square weights. On the arithmetic side the integrated Mangoldt ramp vanishes below log 2, and the elementary terms pair to the negative pole mode. Pair the original summable trivial-zero coefficients before applying integration by parts to their individual modes. The differentiated modes then sum to G on the positive half-line. Evenness doubles the cosine integrals.")),
                    Paragraph(Text("This identity is the restricted-test step in the direct explicit-formula approach to Hyman’s Open Problem 3. The Lean step from the smoothed zero counts to the sharp digit intervals and the resulting zero-side digit limit remains open."))),
                DescribeRole.Theorem))));
}
