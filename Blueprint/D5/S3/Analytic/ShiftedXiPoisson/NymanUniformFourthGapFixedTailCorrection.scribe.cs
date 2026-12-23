using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanUniformFourthGapFixedTailCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed fourth-gap comparison retains its scale weight under cutoff shifts and fixed tails.",
        H("Uniform signed fourth-gap correction with fixed tails"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-fourth-gap-fixed-tail-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapFixedTailCorrection.fourthGap_uniform_fixed_tail_signed_correction"),
                H("Weighted signed expansion with shifted cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real α, β, γ, a natural length ℓ, and δ > 0. Let T be any list of length ℓ with all rates in [0,1−δ]. "
                        + "For natural k ≥ 1 and i ≤ k, and real 0 ≤ λ ≤ k and s ≥ 0, "
                        + "let B be [1 − λ/k, exp(α/k), exp(β/k), exp(γ/k)]. "
                        + "Use the positive remainder at order k−i for the concatenated list T ++ B. "
                        + "The four moving rates retain the original k.")),
                    Paragraph(Text(
                        "Put q=s/(1+s), M=∏(1−t)⁻¹ and μ=∑t/(1−t) over T. "
                        + "On the coordinate tetrahedron put A=αx+βy+γz−λ(1−x−y−z) "
                        + "and Q=(α²x+β²y+γ²z−A²)/2. Let I and L be the integrals of exp(A) "
                        + "and exp(A)(6+Q). Let F be the coordinate triangle integral of "
                        + "exp(βx+γy−λ(1−x−y)), and put H=αI+F.")),
                    Paragraph(Text(
                        "The absolute error of (1+s)P(T ++ B,k−i,s)/k³ from "
                        + "M[I+(L−(q+i+μ)H)/k] is at most C(1+i)²/[k²(1+λ)]. "
                        + "One C ≥ 0 depends only on the three exponents, ℓ and δ.")),
                    Paragraph(Text(
                        "The two cutoff-difference bounds combine through 1+λ=1+k(1−r). "
                        + "They control the weighted backward shift through order zero. "
                        + "The recurrence for each fixed rate transports the affine comparison "
                        + "and adds its geometric first moment. Each mass factor is at most δ⁻¹, so the propagated bound uses only the list length and δ. The reciprocal product at order zero "
                        + "handles i=k. The conclusion applies to the gap remainder before the depth integral."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapFixedTailCorrection"))
        ]));
}
