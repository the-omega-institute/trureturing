using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthStrictTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthStrictTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict coordinate tails at fixed fourth moment",
        H("Strict coordinate tails at fixed fourth moment"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-strict-tail-is-lub"),
                DeclarationHandle.Create(Owner + "isLUB_strict_tail"),
                H("The strict tail is the supremum of the closed optima from above"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(
                    Paragraph(Text(
                        "Fix a coordinate i in positive dimension d, a threshold 0 < t ≤ 1, and a " +
                        "scaled fourth moment c in [1/d, 1]. Among permutation-invariant probability laws " +
                        "on the real unit sphere with d E[Xᵢ⁴] = c, the least upper bound of μ{Xᵢ² > t} " +
                        "is the supremum of zero and the sharp closed probabilities at thresholds " +
                        "u in (t, 1]. In dimension one the moment interval consists of c = 1. " +
                        "At t = 1 the strict probability is zero for every law.")),
                    Paragraph(Text(
                        "For a fixed law and t < 1, the closed events at thresholds " +
                        "t + (1 − t)/(n + 1) increase to the strict event. Continuity from below bounds its " +
                        "probability by the supremum of the closed optima. In the other direction, " +
                        "sharp_closed_tail supplies a mixture of two signed-permutation orbit laws at the same " +
                        "moment for each u > t. Its closed probability at u is a lower bound for its strict " +
                        "probability at t."))),
                DescribeRole.Theorem))));
}
