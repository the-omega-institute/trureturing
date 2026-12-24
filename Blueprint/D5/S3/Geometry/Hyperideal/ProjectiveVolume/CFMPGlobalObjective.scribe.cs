using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPGlobalObjectiveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Global objective trapping on the fixed shared-length carrier",
        H("Global objective trapping on the fixed shared-length carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-fixed-global-objective-trap"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalObjective.small_gap_traps"),
                H("A small tilted objective gap forces the candidate inside the smooth ball"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A supporting slope at the ball boundary is enough; the generalized objective need not be smooth beyond the ball."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-fixed-localized-objective-square"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalObjective.localized_square"),
                H("Within the ball the tilted gap bounds the squared length error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the scalar consequence of the local geometric Hessian estimate, not a global geometry formalization."))), DescribeRole.Theorem))));
}
