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
                        "Let a > 0 and s ≥ 0. The kernel Gₐ(s) is the product of (1+s)⁻² and "
                        + "(a+s)⁻ᵐ. The finite expansion through order L−1 uses coefficients Cⱼ "
                        + "and remainder (−s)ᴸRᴸ(a,s), where Cⱼ = Rʲ(a,0). The remainder recurrence "
                        + "adds one inverse linear factor at a time. It yields Cᴸ−Rᴸ(a,s) = sRᴸ⁺¹(a,s)."))),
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
                        "For L = n+1 real gaps, write Jᴸ(a) for 4/π times the integral of Rᴸ(a,u²), "
                        + "and Iᴸ(a,p) for the same integral weighted by the rational product Qₚ. "
                        + "The difference 2CᴸM(p) − [Jᴸ(a) − Iᴸ(a,p)] lies between zero and "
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
