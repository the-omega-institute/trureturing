using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class MultibandProbePositivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/MultibandProbePositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded integer gap patterns decide positivity of multiband autocorrelations at a fixed number of real probes.",
        H("Finite positivity of multiband autocorrelation probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("multiband-integer-section"),
                DeclarationHandle.Create(Prefix + "sectionMatrix"),
                H("Integer section of the band coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At integer positions m, the entry in row i and column j is the band coefficient at m(j) minus m(i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("multiband-autocorrelation-kernel"),
                DeclarationHandle.Create(Prefix + "kernel"),
                H("The normalized multiband kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum translates of the generator autocorrelation over integer band indices from minus q to q, weighted by the band coefficients. The coefficient at index l multiplies the autocorrelation at lag s minus lL. Divide by the squared L2 norm of the generator."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("multiband-probe-matrix"),
                DeclarationHandle.Create(Prefix + "gram"),
                H("The real probe matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate the multiband kernel at the column probe position minus the row probe position."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("multiband-finite-positivity"),
                DeclarationHandle.Create(Prefix + "all_probes_posSemidef_iff_bounded_patterns"),
                H("Bounded gap tests for every real probe tuple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a positive band separation L, a nonzero square-integrable generator essentially supported in an interval shorter than L, and a positive probe count n. Let q be a nonnegative integer. The finitely supported band coefficients vanish outside integer indices from minus q to q, with the coefficient at the negative index conjugate to the coefficient at the positive index. Every real n-probe matrix is positive semidefinite exactly when each n-position integer section starting at zero with consecutive gaps from 1 through q+1 is positive semidefinite. The central coefficient is real. Either positivity condition forces it to be nonnegative.")),
                    Paragraph(Text("For necessity, place the real probes at the tested integer positions times L. The autocorrelation vanishes at every nonzero integer multiple of L, so the matrix reads the coefficients exactly.")),
                    Paragraph(Text("For sufficiency, sum the probe translates with arbitrary complex weights and decompose the quadratic form into fibers modulo L. Each translated generator occupies at most one site in a fiber, so its sum occupies at most n sites, including when some probes coincide. Pad any smaller section to n sites. Cap each consecutive gap at q+1, so every affected entry remains zero and every within-band difference is preserved. The translated and capped tuple has the tested positivity. Restrict its matrix to the originally occupied sites. The transpose of this principal submatrix gives the fiber quadratic form with the chosen autocorrelation convention. The integral of these forms is nonnegative.")),
                    Paragraph(Text("The test covers a fixed finite probe count. A stationary determinantal point-process interpretation also requires an occupation density between zero and one almost everywhere and the appropriate local trace-class property."))),
                DescribeRole.Theorem))));
}
