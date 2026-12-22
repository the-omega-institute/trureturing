using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedCompactDualDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact capped readout loss equals the infimum of its affine bounds.",
        H("Compact affine duality for capped readout loss"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("feasible-image-compact"),
                DeclarationHandle.Create(Gid + ".feasible_image_compact"),
                H("The compact feasible image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a compact real carrier, a continuous readout on it, a finite cap carried by it, "
                    + "and a real budget. The ordered pairs of the first-moment difference and "
                    + "readout difference of feasible measure pairs form a compact convex set. "
                    + "A negative budget gives the empty set. For a nonnegative budget, the unused cap "
                    + "converts domination into a closed measure equality. Bounded continuous extensions "
                    + "of the coordinate and readout supply the projection."))),
                DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("exists-primal-compact-affine-dual"),
            DeclarationHandle.Create(Gid + ".exists_primal_compact_affine_dual"),
            H("The capped maximum and its affine bounds"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the carrier be a compact subset of the real line and let the readout be "
                    + "continuous there. A finite cap measure is carried by the same set, and the "
                    + "budget is nonnegative. Addition and removal are nonnegative, the addition "
                    + "is carried by the set, and removal is dominated by the cap. Their equal mass "
                    + "is at most half the budget.")),
                Paragraph(Text(
                    "The maximum with equal first moments equals the infimum of the affine bounds. "
                    + "For a given slope, an affine bound holds for the readout difference minus "
                    + "the slope times the moment difference over every feasible pair.")),
                Paragraph(Text(
                    "The unused cap yields a compact feasible family whose image in the plane of "
                    + "moment and readout differences is compact and convex. Strictly separating "
                    + "a point above the maximum at zero moment difference gives affine bounds "
                    + "arbitrarily close to the maximum.")),
                Paragraph(Text(
                    "When feasible pairs give moment differences of both signs, their chord meets "
                    + "the zero-moment axis at a feasible readout. This orders the corresponding "
                    + "lower and upper constraints on the slope. A slope between these constraints "
                    + "gives a bound equal to the maximum."))),
            DescribeRole.Theorem))));
}
