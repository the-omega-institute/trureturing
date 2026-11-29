using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class MarkedRecorderProfileDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed ribbon record profile is preserved in both directions.", H("The signed ribbon record profile is preserved in both directions"),
        Blocks(Describe.Lean(DescribeId.Create("signed-mask-actual-profile-range"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderProfile.signed_mask_actual_profile_range"),
            H("The signed ribbon record profile is preserved in both directions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The actual signed marked chart and the mask determine the phase-only quotient. For every finite alphabet, the attainable pairs of branch probability and probability-weighted partial-transpose norm agree with those of the residual encoders. Every residual encoder lifts along the quotient; zero-probability branches do not require a normalized state."))),
            DescribeRole.Theorem))));
}
