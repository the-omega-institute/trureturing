using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics;

internal sealed class RationalPerturbationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive solving weights survive a rational change of the interior nodes",
        H("Positive solving weights survive a rational change of the interior nodes"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-chebyshev-perturbation"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/RationalPerturbation.rational_perturbation"),
            H("Positive solving weights survive a rational change of the interior nodes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The real parts stay distinct and the interior tangent-half-angle coordinates stay positive. The endpoint phases remain one and minus one. The Chebyshev linear system has positive rational solving weights."))),
            DescribeRole.Theorem))));
}
