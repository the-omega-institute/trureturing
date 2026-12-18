using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPSchlaefliSecantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schlaefli volume secants on the fixed carrier",
        H("Schlaefli volume secants on the fixed carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-schlaefli-volume-secant-upper"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliSecant.secant_upper"),
                H("A linear upper derivative bound gives a quadratic secant gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual interval Hessian and Schlaefli identities are supplied by geometric replay and the written attachment."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-schlaefli-volume-tangent-slice"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliSecant.tangent_slice_strict"),
                H("The full-turn tangent slice strictly loses volume away from its center"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Once the directional derivative bound is supplied the nonzero direction gives strict loss."))), DescribeRole.Theorem))));
}
