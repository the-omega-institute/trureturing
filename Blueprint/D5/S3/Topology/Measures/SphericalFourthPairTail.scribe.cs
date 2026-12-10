using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthPairTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthPairTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp closed coordinate-pair tails at fixed fourth moment",
        H("Sharp closed coordinate-pair tails at fixed fourth moment"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-pair-tail-sharp-closed-pair-tail"),
                DeclarationHandle.Create(Owner + "sharp_closed_pair_tail"),
                H("The sharp closed threshold for distinct coordinate pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(
                    Paragraph(Text(
                        "Let μ be a permutation-invariant probability law on the unit sphere in ℝᵈ, " +
                        "with d ≥ 2 and c = d Eμ[Xᵢ⁴] in [1/d, 1]. Fix distinct coordinates i and j " +
                        "and a common threshold 0 < t ≤ 1. If N counts the coordinates whose squares " +
                        "are at least t, permutation invariance gives μ{Xᵢ² ≥ t and Xⱼ² ≥ t} = " +
                        "Eμ[N(N − 1)]/(d(d − 1)). PairBoundary gives the greatest factorial moment r " +
                        "at each c. Two signed-permutation orbit laws suffice to attain r/(d(d − 1)).")),
                    Paragraph(Text(
                        "Let K be the largest integer k ≤ d with kt ≤ 1, and write F(k) = k(k − 1). " +
                        "For t > 1/d the least energy at count k is Lₖ = kt² + (1 − kt)²/(d − k). " +
                        "When K ≥ 2, the initial chord joins (1/d, 0) to (Lⱼ, F(J)) for " +
                        "J = min(K, ⌊d/2⌋ + 1). The secant slope from the uniform point is proportional " +
                        "to (k − 1)(d − k) for k ≥ 1. When d is even and K ≥ d/2 + 1, " +
                        "the count d/2 gives a point collinear with the endpoints of the initial chord.")),
                    Paragraph(Text(
                        "The consecutive lower-energy knots from J through K follow the initial chord. " +
                        "The first consecutive segment starts at Lⱼ with a strictly smaller slope than " +
                        "the initial chord. Such a segment occurs exactly when K ≥ ⌊d/2⌋ + 2, " +
                        "equivalently t ≤ 1/(⌊d/2⌋ + 2) within the regime t > 1/d.")),
                    Paragraph(Text(
                        "For K ≥ 2 the plateau has value F(K) and ends at " +
                        "U = (1 − (K − 1)t)² + (K − 1)t². It starts at Lₖ with k = K if t > 1/d, " +
                        "and at the uniform profile if t ≤ 1/d. The final chord joins (U, F(K)) " +
                        "to the axis point (1, 0), giving r = K(1 − c)/(2t − Kt²). " +
                        "Reciprocal thresholds include all coordinates that meet the threshold with equality. " +
                        "When K ≤ 1, the pair probability is zero throughout the moment interval.")),
                    Paragraph(Text(
                        "At d = 6, t = 1/5 and c = 17/100, the maximum pair probability is 1/10. " +
                        "The mixture gives weight 3/4 to the uniform squared profile and weight 1/4 to " +
                        "the squared profile (1/5, 1/5, 1/5, 1/5, 1/10, 1/10). Each orbit uses " +
                        "the square roots of the specified profile and averages over signs and permutations."))),
                DescribeRole.Theorem))));
}
