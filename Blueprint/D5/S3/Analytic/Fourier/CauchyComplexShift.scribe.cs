using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyComplexShiftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal complex shifted Cauchy kernel on the principal slit.",
        H("Complex shifted Cauchy integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-cauchy-integrable"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_integrable"),
                H("Absolute integrability on the half-line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The offsets are a = u + δ and b = d + x − δ. If both belong to the "
                    + "principal slit, adding any nonnegative real w leaves them in the slit. "
                    + "The reciprocal product is continuous on each compact subinterval of the "
                    + "closed half-line. Eventually both denominator norms are at least w/2, "
                    + "giving the integrable majorant 4/w²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-cauchy-eq-log"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_eq_log"),
                H("Logarithmic evaluation and coincidence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For offsets a = u + δ and b = d + x − δ in the principal slit, "
                    + "the integral equals (Log b − Log a)/(b − a) when a and b differ. "
                    + "The logarithmic primitive tends to zero at infinity by factoring out "
                    + "the positive real integration variable in each logarithm. At coincidence "
                    + "the reciprocal primitive gives the value 1/a. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10388#issuecomment-7683879136"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-cauchy-continuous-at"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_continuousAt"),
                H("Removable coincidence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At coincidence, the derivative in the complex shift of the logarithm "
                    + "difference is −2/a. The difference of the offsets has slope −2, so the "
                    + "quotient tends to 1/a. Away from coincidence, continuity follows from "
                    + "continuity of the principal logarithm on the slit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-cauchy-of-real"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_ofReal"),
                H("Exact agreement with the real kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With d = 2N and real inward displacement δ, the complex scalar integral "
                    + "equals the complex inclusion of the existing real continued Cauchy "
                    + "integral with b = N − δ as a Bochner integral identity. Both integrals converge when "
                    + "the two offsets lie in the principal slit. The real inclusion preserves the reciprocal factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-cauchy-banks-ae"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_banks_ae"),
                H("One-sided scalar limits and signed jump"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If 2N + x + t > 0, the scalar kernel has upper and lower limits at "
                    + "δ = −t for almost every u in (0,m). The second offset tends to this "
                    + "positive real number, where the principal logarithm is continuous. "
                    + "For u < t, the logarithm of u + δ "
                    + "has respective arguments +π and −π. Its negative sign in the numerator "
                    + "gives the upper-minus-lower jump −2πi/(2N + x − u + 2t) on (0,t). "
                    + "For u > t both limits equal the real continued kernel. The value zero "
                    + "assigned to each bank at u = t is valid for the almost-everywhere "
                    + "statement because the singleton has Lebesgue measure zero. "
                    + "In the physical window, N > 0, t > 0 and x ∈ [0,m] imply the positive "
                    + "second offset, so the same formula applies directly. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10388#issuecomment-7683879136"))),
                DescribeRole.Theorem))));
}
