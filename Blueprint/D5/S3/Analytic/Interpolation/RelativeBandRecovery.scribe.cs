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
                        + "Suppose L is carried by [l₁,l₂] and R by [r₁,r₂], with l₂ ≤ r₁. "
                        + "Take m ≥ 0 and finite η ≥ 0, with mL ≤ min(η,1)Q and mR ≤ ηQ.")),
                    Paragraph(Text(
                        "The measure A = Q − mL + mR is a probability between max(1−η,0)Q and (1+η)Q. "
                        + "For every real Q-integrable readout, its integral against A minus its integral against Q "
                        + "equals the integral against mR minus the integral against mL. "
                        + "When m > 0 this equals m times the difference between the integrals against R and L. "
                        + "At m = 0 both scaled measures vanish and A = Q.")),
                    Paragraph(Text(
                        "Write Kₜ(w) = max(1−t/w,0), lo = max(a,l₁), and hi = min(b,r₂). "
                        + "At every nonnegative threshold t the survival increase is at least "
                        + "m(Kₜ(r₁)−Kₜ(l₂)) and at most m(Kₜ(hi)−Kₜ(lo)). "
                        + "The uniform upper bound m(hi−lo)/hi follows by maximizing the kernel "
                        + "oscillation over t. The difference of the strict upper tails equals m throughout [l₂,r₁).")),
                    Paragraph(Text(
                        "The two transferred measures have equal mass. The bound on mL ensures it can be removed from Q. "
                        + "The finite cap on mR preserves integrability of Q-integrable readouts. For t in the separating gap, L "
                        + "contributes zero to the strict upper tail and R contributes all its mass. "
                        + "When l₂ = r₁ the gap is empty."))),
                DescribeRole.Theorem))));
}
