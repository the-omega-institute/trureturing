using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class ThreeBandPhaseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/ThreeBandPhase.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lag support controls which determinant orders detect the phase of a three-band kernel.",
        H("Phase contrast in three-band spectral determinants"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-band-kernel"),
                DeclarationHandle.Create(Prefix + "kernel"),
                H("A kernel with three lag bands"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The central band is given by a real profile H. Add translates by L and minus L with coefficients r times exp of the positive and negative phase, respectively."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("three-band-phase-cancellation"),
                DeclarationHandle.Create(Prefix + "det_eq_of_order_mul_width_le"),
                H("Phase cancellation below the band separation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose H vanishes at and beyond a positive half-width w. When the number n of probes times w is at most L, all phases give the same determinant for every real probe list of length n.")),
                    Paragraph(Text("For two or more probes the three open bands are disjoint. A nonzero determinant term assigns each of its lags to an integer band center and a residual of absolute value less than w. The lags sum to zero because the columns are permuted. Therefore the residual sum has absolute value less than L and cannot cancel a nonzero integer multiple of L. The total band index is zero, so the phase factors multiply to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-band-equispaced-contrast"),
                DeclarationHandle.Create(Prefix + "det_sub_equispaced"),
                H("The two oriented cycles give the phase contrast"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use an even profile, disjoint open bands, and equally spaced probes at spacing d equal to L divided by the number of probes. When d is at least w/2 and below w, the two phases give a determinant difference equal to twice r, times the sign of the full cycle, times H(d) to the number of probes, times the difference of the phase cosines.")),
                    Paragraph(Text("The allowed nonzero off-diagonal entries are nearest-neighbor edges and the two corner edges. A term using one corner but not the opposite corner must move by a unit displacement with the opposite sign at every other vertex. This determines one of the two full cycles. All other terms are phase independent.")),
                    Paragraph(Text("For L greater than 2w the first eligible number is the integer part of L/w plus one. If H is positive strictly inside the band, r is positive, and the phase cosines differ, the determinant difference is nonzero at that order. Endpoint vanishing matters when L/w is an integer. The result concerns the kernel determinants. The point-process interpretation uses a scalar occupation model with the appropriate positive contraction."))),
                DescribeRole.Theorem))));
}
