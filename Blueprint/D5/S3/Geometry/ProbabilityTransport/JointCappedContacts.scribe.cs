using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedContactsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedContacts";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A baseline cap on negative contact densities characterizes nonnegative attainment.",
        H("Contact means under a nonnegative baseline"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-nonnegative-attainer-iff-capped-common-mean"),
            DeclarationHandle.Create(Gid + ".exists_nonnegative_attainer_iff_capped_common_mean"),
            H("Attainment with a cap on removed density"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a measure on the real line, an almost-everywhere nonnegative baseline "
                    + "and an affine fit with absolute residual bounded by a positive tolerance "
                    + "almost everywhere. For a positive budget, the affine pairing bound "
                    + "is attained by a signed perturbation preserving both moments and "
                    + "nonnegativity exactly when the positive and negative contact levels "
                    + "carry nonnegative unit densities with integrable time products and a "
                    + "common time mean. Half the budget times the negative contact density "
                    + "must be bounded by the baseline almost everywhere.")),
                Paragraph(Text(
                    "An attaining perturbation uses the full budget, with half of it "
                    + "in each sign. Nonnegativity limits the removed part pointwise. "
                    + "Conversely, scaling the difference of the contact densities by half "
                    + "the budget yields an attaining perturbation and preserves nonnegativity."))),
            DescribeRole.Theorem))));
}
