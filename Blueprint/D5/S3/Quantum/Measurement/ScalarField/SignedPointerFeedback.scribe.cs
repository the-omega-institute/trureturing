using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ScalarField;

internal sealed class SignedPointerFeedbackDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback";
    private const string Digest = "A bounded donor-pointer feedback loop preserves the record and controls the single-pass error.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Signed donor and pointer feedback"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-pointer-feedback"),
                DeclarationHandle.Create(Gid + ".signed_pointer_feedback"),
                H("The pointer reverses with controlled feedback error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On a real Banach space, let a bounded linear map K have norm at "
                        + "most eta, with eta strictly less than one. The donor begins with "
                        + "an arbitrary prescribed input c. In either sector the donor adds the "
                        + "signed feedback from the pointer, and the pointer is the signed "
                        + "image of the donor under K.")),
                    Paragraph(Text(
                        "Substitution gives the same equation for the donor in both "
                        + "sectors: subtract K squared applied to the donor to recover c. "
                        + "The norm bound makes this operation invertible. Thus both "
                        + "sectors share the unique donor, and their pointers are negatives "
                        + "of each other.")),
                    Paragraph(Text(
                        "The correction to the single-pass pointer is K squared applied "
                        + "to the exact pointer. Its norm is at most eta cubed times the "
                        + "norm of c divided by one minus eta squared. In the other "
                        + "direction, the norm of the exact pointer is at least the norm "
                        + "of the single-pass pointer divided by one plus eta squared. "
                        + "In particular, a nonzero single-pass pointer stays nonzero."))),
                DescribeRole.Theorem))));
}
