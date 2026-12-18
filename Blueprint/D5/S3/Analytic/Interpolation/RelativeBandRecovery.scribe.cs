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
                        "Fix a reference probability Q on [a,b] with a > 0. Let L and R be probabilities "
                        + "carried almost everywhere by [l₁,l₂] and [r₁,r₂], where a ≤ l₁ ≤ l₂ ≤ r₁ ≤ r₂. "
                        + "Let m ≥ 0 and 0 ≤ η ≤ 1. Assume that mL and mR are each bounded by ηQ.")),
                    Paragraph(Text(
                        "There is a probability A between (1−η)Q and (1+η)Q. Its first-transition survival "
                        + "differs from that of Q by at most m(r₂−l₁)/a at every nonnegative threshold. "
                        + "For every threshold in [l₂,r₁), its strict upper tail exceeds that of Q by exactly m.")),
                    Paragraph(Text(
                        "Subtract mL from Q and add mR. The two removed and added measures have equal mass. "
                        + "Their integrals of the survival kernel differ by at most m times the kernel's "
                        + "oscillation on [l₁,r₂]. On the separating gap the left band contributes zero "
                        + "to the strict tail and the right band contributes all its mass."))),
                DescribeRole.Theorem))));
}
