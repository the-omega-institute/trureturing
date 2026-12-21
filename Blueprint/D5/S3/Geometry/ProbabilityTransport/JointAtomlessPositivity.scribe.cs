using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointAtomlessPositivityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A null interior support point permits a positivity violation at every positive budget.",
        H("Positivity near a support point of zero mass"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-negativity-of-null-middle"),
            DeclarationHandle.Create(Gid + ".exists_negativity_of_null_middle"),
            H("Violation with two zero moments"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let Q be a finite measure on the real line and h an integrable, "
                    + "almost-everywhere nonnegative baseline. Suppose the middle of "
                    + "three strictly ordered support points has zero singleton mass. "
                    + "For every positive budget there is a signed density whose "
                    + "ordinary and time-weighted integrals are zero. The density and its "
                    + "product with time are integrable. The integral of its absolute value "
                    + "is at most the budget. The perturbed density is negative on "
                    + "a set of positive measure.")),
                Paragraph(Text(
                    "The baseline integral is small on a sufficiently short neighborhood "
                    + "of the middle point. A continuous tent supported there supplies "
                    + "a strict pairing witness from the three support points. If the "
                    + "perturbed density were nonnegative, its pairing would be bounded "
                    + "by the baseline integral on that neighborhood."))),
            DescribeRole.Theorem))));
}
