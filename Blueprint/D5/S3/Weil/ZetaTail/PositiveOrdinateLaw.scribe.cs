using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class PositiveOrdinateLawDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/PositiveOrdinateLaw";
    private const string Digest =
        "The corrected positive zero spectrum has a sharp logarithmic moment threshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-ordinate-log-moment-two-terms"),
                DeclarationHandle.Create(Gid + ".referenceLaw_logMomentTail_twoTerms"),
                H("Two-term asymptotic at a strict cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a real exponent s > 2 and let Wₛ(G) be the integral of t/(log t)^s "
                        + "against the corrected reference measure on the strict tail (G,∞). "
                        + "There exist G₀ > 1 and C ≥ 0 such that for every G ≥ G₀, the absolute "
                        + "difference between Wₛ(G) and "
                        + "[(log G)^(2−s)/(s−2) − log(2π)(log G)^(1−s)/(s−1)]/(πM) "
                        + "is at most C(log G)^(2−s)/G.")),
                    Paragraph(Text(
                        "Apply partial summation to the multiplicity-counting measure on (G,V]. "
                        + "The cumulative zero-count residual controls both the endpoint term and "
                        + "its integral against the derivative of the logarithmic weight. The smooth "
                        + "density integrates to the two displayed terms. The correction from "
                        + "t² to t²+1/4 is bounded by 1/(4G²) times the uncorrected tail integral.")),
                    Paragraph(Text(
                        "The two-term estimate and its error bound are unconditional. Probability "
                        + "normalization uses the frozen critical-line theorem as above. Brent, Platt "
                        + "and Trudgian use half weights at zero ordinates at an endpoint in Theorem 1 "
                        + "and Lemma 3 of Accurate estimation of sums over zeros of the Riemann "
                        + "zeta-function (arXiv:2009.13791). Here the right-closed count gives the "
                        + "boundary term for a strict lower cutoff."))),
                DescribeRole.Theorem))));
}
