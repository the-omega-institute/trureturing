using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Antipodal obstruction and reflection of actual recovery latitude",
        H("Antipodal obstruction and reflection of actual recovery latitude"), Blocks(
            Describe.Lean(DescribeId.Create("rt-physical-latitude-antipodal"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection.antipodal_bound"),
                H("Antipodal positivity gives the exact quadratic lower bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Test the original calibrated matrix on the sum of two antipodal site coordinates. Unit two-spinor normalization bounds the real overlap by one. The result excludes threshold at most one quarter on the full open central band."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-latitude-reflected"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection.physical_reflection"),
                H("Reflection preserves actual normalized two-spinor feasibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugate each companion row and rephase it by the squared source mode. The calibrated matrix becomes its entrywise conjugate; neither its PSD criterion nor the all-ones term changes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-latitude-balanced-exact"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection.balanced_exact"),
                H("The exact balanced latitude threshold is one half"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The antipodal bound is attained by an explicit rank-two normalized companion with odd Fourier weights one quarter and three quarters. Greater thresholds add a positive all-ones component."))), DescribeRole.Theorem))));
}
