using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFourthGapFixedTailCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed cutoff term of a four-rate remainder with finite subcritical tails and shifted order.",
        H("Fourth-gap correction with fixed tail rates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-fixed-tail-first-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection.fourthGap_fixed_tail_first_correction"),
                H("Geometric mass and order displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/flajolet2009analytic")),
                Blocks(
                    Paragraph(Text(
                        "Keep the rates [r, exp(α/k), exp(β/k), exp(γ/k)] on the original "
                        + "mesh k. For a fixed finite tail T in [0,1), put M equal to the "
                        + "product of (1−t)⁻¹ and μ equal to the sum of t/(1−t) over T, "
                        + "counting repeated rates.")),
                    Paragraph(Text(
                        "Let A be the triangular exponential integral, L(a,b) the integral "
                        + "of exp(at+b(1−t)) on the unit segment, S = L(α,β) + L(β,γ) + L(γ,α), "
                        + "D = L(α,β) + γA, and H = αA + L(β,γ). Put "
                        + "B = S/2 − rD/(1−r) − sH/(1+s).")),
                    Paragraph(Text(
                        "For k ≥ 1, 0 ≤ i ≤ k, 0 ≤ r < 1, and s ≥ 0, multiply the "
                        + "order-(k−i) remainder by (1−r)(1+s)/k². Its distance from "
                        + "M[A + (B−(i+μ)H)/k] is at most C(1+i)²/[k(1−r)]². "
                        + "One C works for all four varying parameters once T and the three exponents are fixed.")),
                    Paragraph(Text(
                        "The spectral recurrence expresses the normalized forward order increment "
                        + "at s = 1 through the difference of the values at s = 0 and s = 1. "
                        + "Second order differences control transport to every other nonnegative "
                        + "s and telescoping back to order k−i. Each tail rate t applies the "
                        + "recurrence g(n+1) = f(n+1) + tg(n). For an affine input in n, "
                        + "the output gains the geometric mass factor and an additional delay t/(1−t). "
                        + "The reciprocal product bounds the order-zero contribution.")),
                    Paragraph(Text(
                        "The estimate covers the empty tail and order zero. For a bounded shift "
                        + "with r bounded away from one, the remaining error is of order k⁻². "
                        + "An integrated critical-mass expansion also needs the depth factor."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail"))
        ]));
}

