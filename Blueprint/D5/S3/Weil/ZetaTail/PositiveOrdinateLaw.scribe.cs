using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class PositiveOrdinateLawDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/PositiveOrdinateLaw";
    private const string DigestText =
        "The corrected positive zero spectrum has a sharp logarithmic moment threshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DocumentHeader.Create(
            GidRef.Create(Gid),
            Generality.Instance,
            GidRef.Create("D5/B/S3/Weil/ZetaTail/PositiveOrdinateLaw"),
            new EvidenceMirror.Waiver(WaiverReason.Create("analytic-inequality")),
            [],
            Digest.Create(DigestText)),
        H("The logarithmic moment of the corrected positive zero spectrum"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordinate-reference-law"),
                DeclarationHandle.Create(Gid + ".referenceLaw"),
                H("The corrected reference measure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Restrict the multiplicity-weighted zero counting measure to the positive real ray. "
                    + "Write M for firstLiMass, twice the actual first Li coefficient. "
                    + "Weight the restricted measure at t by 2/[M(t²+1/4)]."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-ordinate-log-moment-tail"),
                DeclarationHandle.Create(Gid + ".referenceLaw_logMomentTail"),
                H("Normalization and strict logarithmic moment tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The exact RiemannHypothesis input proves that the reference measure is a probability. "
                        + "For the tail estimate, there is an unconditional cutoff G ≥ 2. For g ≥ G and s ≥ 0, let T be the "
                        + "extended nonnegative integral of t/(log t)^s against that measure on (g,∞). "
                        + "For s > 2 write I = (log g)^(2−s)/[(s−2)log 2]. "
                        + "Then T is at least (1/M)[I/(4π 2^(s+1))] and at most "
                        + "(2/M)[((log g)^(1−s)+I)/π]. If s ≤ 2 then T is infinite.")),
                    Paragraph(Text(
                        "The proof identifies the right-closed interval mass of the counting measure "
                        + "with Ncount, including analytic multiplicities. The actual positive spectrum "
                        + "agrees with this measure after restriction and reweighting. The zeroth "
                        + "centered Li kernel sums to M/2 on the positive ordinates, so the weight "
                        + "normalizes the measure. The limiting counts at x and 2x give the two-sided "
                        + "dyadic estimates. On the strict tail the weighted readout kernel lies between "
                        + "1/M and 2/M times the kernel of the dyadic logarithmic moment theorem.")),
                    Paragraph(Text(
                        "The frozen riemannHypothesis from D5.S3.Zeros.GRH gives Re(ρ) = 1/2 for each "
                        + "counted strip zero. This identifies the critical-line coordinates in the "
                        + "positive-spectrum Li kernel."))),
                DescribeRole.Theorem))));
}
