using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class FourierCompanionStripDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No-twirl exclusion on a continuous four-source companion strip",
        H("No-twirl exclusion on a continuous four-source companion strip"), Blocks(
            Describe.Lean(DescribeId.Create("rt-original-fourier-frob-debt"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourierCompanionStrip.corrected_frob_debt"),
                H("The original Fourier residual has an exact squared debt bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant Fourier mode correction is retained instead of replacing the original matrix by its twirl."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-original-companion-strip"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourierCompanionStrip.original_residual_excludes_strip"),
                H("The corrected original residual contradicts the rank-gap bound up to one quarter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoint retains explicit dual, off-diagonal positivity and rank-gap supplier hypotheses. This scoped chart is not general quantum resource recovery."))), DescribeRole.Theorem))));
}
