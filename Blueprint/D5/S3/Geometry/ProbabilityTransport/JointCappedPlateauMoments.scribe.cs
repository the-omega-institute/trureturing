using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedPlateauMomentsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Matching the first moments at an attaining positive cutoff is an intersection of closed intervals.",
        H("First-moment matching at a positive cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-mass-defect-interval"),
                DeclarationHandle.Create(Gid + ".fixed_mass_defect_interval"),
                H("All defects at a prescribed mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the prescribed-mass cutoff conditions, the cutoff certificate gives the greatest "
                    + "corrected payoff. At the chosen mass, the first-moment defects of pairs attaining it "
                    + "fill the difference of the addition and removal moment intervals. The existence "
                    + "of an equal-moment attainer is the zero membership case."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-greatest-upper-fill"),
                DeclarationHandle.Create(Gid + ".exists_greatest_upper_fill"),
                H("Upper fill at a prescribed mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a measurable integrable score under a finite cap, prescribe a mass "
                    + "strictly between zero and the cap mass. Filling the strict upper tail "
                    + "and part of the threshold level attains the largest integral."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-least-lower-fill"),
                DeclarationHandle.Create(Gid + ".exists_least_lower_fill"),
                H("Lower fill at a prescribed mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Filling the strict lower tail and part of the threshold level attains "
                    + "the smallest integral under the same finite-measure constraints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-attainable-integral-icc"),
                DeclarationHandle.Create(Gid + ".exists_attainable_integral_Icc"),
                H("All attainable integrals form a closed interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The dominated submeasures of any feasible mass realize the closed interval "
                    + "between the two extreme integrals. Convex mixtures fill the interval. "
                    + "At mass zero or full cap mass the interval is a singleton."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-mass-moment-intersection"),
                DeclarationHandle.Create(Gid + ".fixed_mass_moment_intersection"),
                H("Moment matching at a prescribed common mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a slope for a continuous readout on a nonempty compact real carrier "
                    + "with a finite cap carried by it. The prescribed mass lies between the "
                    + "strict and closed tail masses at a nonnegative cutoff and is at most the "
                    + "budget. A positive cutoff requires the prescribed mass to equal the budget. "
                    + "The cutoff certificate gives the greatest corrected payoff. Equal-moment "
                    + "attainment at the prescribed mass is equivalent to intersection of the "
                    + "addition interval and the removal interval, including fractional fills "
                    + "of the cutoff level."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-cutoff-moment-intersection"),
                DeclarationHandle.Create(Gid + ".positive_cutoff_moment_intersection"),
                H("Interval criterion for an equal-moment optimizer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At a positive cutoff with the strict and closed tail masses bracketing "
                    + "the budget, the removal uses all capacity above the cutoff and fills the "
                    + "remaining mass on the cutoff level. The addition is carried by the "
                    + "maximizing set of the corrected readout. An attaining pair with equal "
                    + "first moments exists exactly when their moment intervals intersect."))),
                DescribeRole.Theorem))));
}
