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
                    Paragraph(Text("For two or more probes the three open bands are disjoint. A nonzero determinant term assigns each of its lags to an integer band center and a residual of absolute value less than w. The lags sum to zero because each probe occurs once on each side of the permuted differences. Therefore the residual sum has absolute value less than L and cannot cancel a nonzero integer multiple of L. The total band index is zero, so the phase factors multiply to one."))),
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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-band-circular-gap"),
                DeclarationHandle.Create(Prefix + "circularGap"),
                H("Successive gaps over one period"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The last gap adds L to the difference from the final probe back to the first probe. This gives positive gaps summing to L for strictly ordered probes with span less than L."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("three-band-ordered-contrast"),
                DeclarationHandle.Create(Prefix + "det_sub_ordered"),
                H("The phase contrast is a product over the circular gaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let H be even and vanish at every lag of absolute value at least w. Take n at least three and (n minus 1) times w at most L. Positive w gives disjoint open bands whose boundaries may touch. For nonpositive w the support condition forces H to be zero. For strictly ordered probes of span less than L, the difference of the two determinants is the product of H over the circular gaps times twice the amplitude, the sign of an n-cycle, and the difference of the phase cosines.")),
                    Paragraph(Text("In a phase-sensitive permutation product the total band index has magnitude one. The residuals all have the same strict sign. A residual of the opposite sign or zero would leave at most n minus 1 residuals to span L, and their absolute sum is strictly below L. In the forward orientation the span rules out negative band indices, so exactly one transition uses the positive side band. Every other transition advances in the probe order. The only possible return is from the last probe to the first, and the other transitions must each advance one place. The reverse orientation follows by inversion. When a circular gap reaches or exceeds w the phase contrast vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-band-optimal-spacing"),
                DeclarationHandle.Create(Prefix + "det_sub_ordered_norm_le"),
                H("Equal gaps maximize contrast for a log-concave profile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At the first distinguishing order, L lies strictly below n times w. For positive amplitude and a profile positive on the positive half of the band, concavity of its logarithm there bounds the absolute contrast by the equally spaced value. Strict concavity and a nonzero cosine difference make equality equivalent to all circular gaps being equal.")),
                    Paragraph(Text("When all gaps lie inside the band, apply finite Jensen to the logarithm of each positive gap weight. The mean gap is L/n, and exponentiation bounds the product. If a gap falls outside the band the product is zero, while the equally spaced product is positive. Point-process use also requires an admissible occupation."))),
                DescribeRole.Theorem))));
}
