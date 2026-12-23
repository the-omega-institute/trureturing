using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointInfiniteSupportPositivityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite measure with infinite support has no positive automatic positivity budget.",
        H("Positivity on infinite support"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-negativity-of-infinite-support"),
            DeclarationHandle.Create(Gid + ".exists_negativity_of_infinite_support"),
            H("Violation at every positive budget"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let Q be a finite measure on the real line with infinite support. "
                    + "Let h be an integrable, almost-everywhere nonnegative baseline. "
                    + "Every positive budget admits a signed perturbation whose ordinary "
                    + "and time-weighted integrals vanish. The perturbation and its product "
                    + "with time are integrable, and the integral of its absolute value "
                    + "is at most the budget. The perturbed density is negative on a set "
                    + "of positive measure.")),
                Paragraph(Text(
                    "Choose finitely many support sites. Keep the two extreme chosen sites "
                    + "and put disjoint balls around the remaining sites. With enough sites "
                    + "the integrability of h forces a ball whose baseline integral is below "
                    + "one quarter of the budget. A continuous negative tent on that ball "
                    + "gives a strict pairing that exceeds the bound imposed by nonnegativity."))),
            DescribeRole.Theorem))));
}
