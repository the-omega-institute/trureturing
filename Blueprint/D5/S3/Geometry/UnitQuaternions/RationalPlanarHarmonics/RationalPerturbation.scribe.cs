using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics;

internal sealed class RationalPerturbationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A suitable rational perturbation has positive solving weights",
        H("A suitable rational perturbation has positive solving weights"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-chebyshev-perturbation"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/RationalPerturbation.rational_perturbation"),
            H("A suitable rational perturbation has positive solving weights"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("There are rational interior parameters close to the regular-polygon parameters whose real parts remain distinct and whose interior tangent-half-angle coordinates are positive. The endpoint phases remain one and minus one. The Chebyshev linear system has positive rational solving weights."))),
            DescribeRole.Theorem))));
}
