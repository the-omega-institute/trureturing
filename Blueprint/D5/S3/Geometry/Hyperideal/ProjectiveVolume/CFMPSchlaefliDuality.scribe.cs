using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPSchlaefliDualityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dual co-volume estimates on the fixed carrier",
        H("Dual co-volume estimates on the fixed carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-schlaefli-finite-covol-cancellation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliDuality.covolFin_hasDerivAt"),
                H("Schlaefli cancellation makes the angle vector the co-volume gradient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite product rule cancels all terms involving the change in angles."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-covol-reversed-angle-secant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliDuality.dual_secant_bounds_fin"),
                H("Co-volume residual bounds follow from the reversed angular secant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The length residual is negative twice the reversed angle-volume residual. The application uses the certified fixed-carrier angle segment, and needs no separate length-chord hypothesis."))), DescribeRole.Theorem))));
}
