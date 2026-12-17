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
                        "probability at t.")),
                    Paragraph(Text(
                        "For Quantum Geometry §12.4, take d = 3, c = 3/5, and t = 1/2. Every closed " +
                        "threshold u in (1/2, 1] permits at most one counted coordinate. At u = 3/5, " +
                        "the moment lies on the closed constant-count segment, and the orbit mixture " +
                        "realizes probability 1/3 there. Its strict probability at t = 1/2 reaches the " +
                        "same upper bound. The closed event at t = 1/2 has maximum probability 3/5."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-strict-tail-explicit"),
                DeclarationHandle.Create(Owner + "sharp_strict_tail"),
                H("The piecewise strict count envelope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(
                    Paragraph(Text(
                        "Let K be the largest integer j ≤ d with jt < 1. At t = 1/n with " +
                        "1 ≤ n ≤ d, K = n − 1. Write Lⱼ = jt² + (1 − jt)²/(d − j), " +
                        "U = (1 − (K − 1)t)² + (K − 1)t², and let m be the lower knot with j = K " +
                        "for t > 1/d, or 1/d for t ≤ 1/d. Divide the resulting count by d " +
                        "to obtain the strict probability supremum.")),
                    Paragraph(Text(
                        "At t = 1 the count is zero. For t < 1 and c = 1/d it is d if " +
                        "t < 1/d and zero otherwise. Above c = 1/d, the initial pieces at " +
                        "t > 1/d interpolate the counts j and j + 1 over Lⱼ < c ≤ Lⱼ₊₁ " +
                        "for j < K. The count is K on m < c < U, and " +
                        "1 + (1 − c)/(2t − Kt²) on U ≤ c ≤ 1.")),
                    Paragraph(Text(
                        "In a sufficiently small right neighborhood of t the closed count cap " +
                        "equals K. Above 1/d the lower knots are nondecreasing in the threshold. " +
                        "The upper knot is nonincreasing while the cap remains K. This selects a continuous closed formula on " +
                        "the right even when c is a knot. At t = 1/d and c > 1/d the lower knots " +
                        "converge below c, leaving the plateau and final piece."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-strict-tail-attainment"),
                DeclarationHandle.Create(Owner + "isGreatest_strict_tail_iff"),
                H("Exactly when the strict supremum is attained"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(
                    Paragraph(Text(
                        "The strict supremum is attained at t = 1, at either moment endpoint " +
                        "c = 1/d or c = 1, and on the open plateau m < c < U. In these cases " +
                        "the closed theorem supplies an admissible signed-permutation orbit mixture. " +
                        "For the plateau one can use a slightly higher closed threshold at which " +
                        "the same moment still belongs to the plateau. At t = 1 every admissible law " +
                        "has strict probability zero.")),
                    Paragraph(Text(
                        "For any fixed profile the closed count at a sufficiently close higher " +
                        "threshold equals the strict count. On the initial piece this makes the " +
                        "lower energy inequality strict whenever the count is positive. On the " +
                        "final piece the affine bound is strict wherever the energy is below one. " +
                        "Integrating excludes equality on the initial pieces above the uniform " +
                        "moment and on the final piece below the vertex moment."))),
                DescribeRole.Theorem))));
}
