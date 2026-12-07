using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFiniteGapMovingDepthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact quadratic correction for arbitrary finite gaps at moving depth",
        H("The quadratic gap-defect coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("depth-remainder-expansion"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth.depth_remainder_expansion"),
                H("The positive remainder of the mixed-rate resolvent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a > 0, s ≥ 0, and a natural number m, the kernel Gₐ(s) is the product "
                        + "of (1+s)⁻² and (a+s)⁻ᵐ. For each natural order L, "
                        + "Gₐ(s) equals the sum of (−s)ʲ Cⱼ(a) over 0 ≤ j < L plus "
                        + "(−s)ᴸ Rᴸ(a,s), where Cⱼ(a) = Rʲ(a,0). "
                        + "The remainder recurrence adds one inverse linear factor at a time. "
                        + "It yields Cᴸ(a) − Rᴸ(a,s) = s Rᴸ⁺¹(a,s)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-gap-quadratic-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth.finite_gap_quadratic_bound"),
                H("A uniform quadratic error bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For L = n+1 real gaps and u > 0, set Qₚ(u) = ∏ᵢ u²/(u²+pᵢ²). "
                        + "The gap mass M(p) is 2/π times the integral of 1−Qₚ(u) over (0, ∞). "
                        + "Write Jᴸ(a) for 4/π times the integral of Rᴸ(a,u²) over (0, ∞), "
                        + "and Iᴸ(a,p) for the same integral weighted by Qₚ(u). For every a > 0, "
                        + "the difference 2Cᴸ(a)M(p) − [Jᴸ(a) − Iᴸ(a,p)] lies between zero and "
                        + "Jᴸ⁺¹(a) times the sum of squared gaps. The identity for Cᴸ−Rᴸ and the "
                        + "pointwise bound u²(1−Qₚ) ≤ Σᵢpᵢ² give the estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-gap-quadratic-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth.finite_gap_quadratic_limit"),
                H("The bound gives the exact quadratic coefficient in the limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the kernel order and gap count. Along a countably generated filter, "
                        + "let a tend to a₀ > 0, every gap tend to zero, and the sum of squared gaps "
                        + "be eventually positive. Divide the preceding error by that sum. "
                        + "The quotient tends to Jᴸ⁺¹(a₀). The normalized rational deficit tends to "
                        + "one at every u > 0 after multiplying by u², and the positive remainder "
                        + "is uniformly dominated by a multiple of (1+u²)⁻¹.")),
                    Paragraph(Text(
                        "The integral statements allow repeated and zero gap coordinates. A "
                        + "root-displacement application needs its own relation to the resolvent."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Quantum/Subentropy/KernelBounds"))
        ]));
}
