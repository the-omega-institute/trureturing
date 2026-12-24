using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointMomentAttainmentDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointMomentAttainment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the affine upper bound for two-moment losses.",
        H("When a signed density attains the affine bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("pairing-eq-budget-mul-iff"),
            DeclarationHandle.Create(Gid + ".pairing_eq_budget_mul_iff"),
            H("Full budget and signed contact"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "An affine fit with positive error bound d supplies an upper bound "
                    + "on the pairing for densities with two zero moments. Equality "
                    + "requires using the full absolute-integral budget. Almost everywhere "
                    + "the positive part must be carried by the level d of the residual "
                    + "and the negative part by the level minus d.")),
                Paragraph(Text(
                    "The two moment identities cancel the entire affine term. The "
                    + "integrated nonnegative gap between the pointwise bounds is zero "
                    + "exactly when the gap is zero almost everywhere."))),
            DescribeRole.Theorem))));
}
