using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class RelativeBandRecoveryDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/RelativeBandRecovery";
    private const string Digest =
        "Transferring mass between two bands preserves fixed relative measure bounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Mass transfer between two separated sector-time bands"),
        Blocks(
            Describe.Lean(DescribeId.Create("relative-band-recovery-law"),
                DeclarationHandle.Create(Gid + ".exists_relative_recovery_law_of_separated_bands"),
                H("Survival and tail discrepancies from a band transfer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let Q, L and R be probabilities on [a,b], with a > 0. "
                        + "Suppose L is carried by [l₁,l₂] and R by [r₁,r₂], where a ≤ l₁ and l₂ ≤ r₁. "
                        + "Take m ≥ 0 and 0 ≤ η ≤ 1, with mL ≤ ηQ and mR ≤ ηQ.")),
                    Paragraph(Text(
                        "The measure A = Q − mL + mR is a probability between (1−η)Q and (1+η)Q. "
                        + "For every real Q-integrable readout, its integral against A minus its integral against Q "
                        + "is m times the difference between the integrals against R and L.")),
                    Paragraph(Text(
                        "At every nonnegative threshold t, integrating the kernel max(1−t/w,0) "
                        + "gives a survival increase between zero and m(r₂−l₁)/r₂. The factor (r₂−l₁)/r₂ "
                        + "is the maximal oscillation of the kernel on [l₁,r₂] over nonnegative thresholds. "
                        + "Throughout [l₂,r₁), the difference of the strict upper tails equals m.")),
                    Paragraph(Text(
                        "The two transferred measures have equal mass. For t in the separating gap, L "
                        + "contributes zero to the strict upper tail and R contributes all its mass. "
                        + "When m = 0 the transfer gives A = Q. When l₂ = r₁ the gap is empty."))),
                DescribeRole.Theorem))));
}
