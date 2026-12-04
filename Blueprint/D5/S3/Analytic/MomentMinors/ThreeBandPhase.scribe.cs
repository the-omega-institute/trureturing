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
                    Paragraph(Text("Suppose H vanishes at all lags with absolute value at least w. When the number n of probes times w is at most L, all phases give the same determinant for every real probe list of length n. If w is nonpositive, the profile vanishes identically.")),
                    Paragraph(Text("For two or more probes the three open bands are disjoint. A nonzero determinant term assigns each of its lags to an integer band center and a residual of absolute value less than w. The lags sum to zero because the columns are permuted. Therefore the residual sum has absolute value less than L and cannot cancel a nonzero integer multiple of L. The total band index is zero, so the phase factors multiply to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-band-equispaced-contrast"),
                DeclarationHandle.Create(Prefix + "det_sub_equispaced"),
                H("The two oriented cycles give the phase contrast"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use at least three equally spaced probes with positive spacing d and L equal to d times the number of probes. Suppose w is at most 2d and H vanishes at every lag of absolute value at least w. The determinant for phase phi minus the determinant for phase psi comes from the two oriented cycle terms. Their coefficients contain the sign of the cycle, r, and the corresponding powers of H at minus d and d.")),
                    Paragraph(Text("The allowed nonzero off-diagonal entries are nearest-neighbor edges and the two corner edges. A nonzero determinant term that uses exactly one corner must move by a unit displacement with the opposite sign at every other vertex. This determines one of the two full cycles. All other terms are phase independent.")),
                    Paragraph(Text("At and beyond d equal to w the contrast vanishes. For positive w and L greater than 2w the first eligible number is the integer part of L/w plus one. For even H the oriented weights agree and the phase dependence reduces to twice the difference of the cosines. If H is positive strictly inside the band, r is positive, and the cosines differ, the contrast is nonzero at that order, including when L/w is an integer. The result concerns the kernel determinants. The point-process interpretation uses a scalar occupation model with the appropriate positive contraction."))),
                DescribeRole.Theorem))));
}
