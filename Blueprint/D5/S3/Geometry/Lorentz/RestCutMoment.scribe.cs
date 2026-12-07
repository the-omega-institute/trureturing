using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class RestCutMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a two-species scalar multiplet with positive mass and gradient matrices and a nonzero commutator, the normalized rest moment is positive and strictly decreases with radius.",
        H("Strict radial comparison for a two-species rest cut"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strictly-decreasing-moment"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/RestCutMoment.strictly_decreasing_moment"),
                H("The normalized moment decreases strictly"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use a real symmetric two-by-two mass-squared matrix with positive leading diagonal entry and positive determinant. In a basis with diagonal spatial gradient matrix, require both gradient entries positive and the mass–gradient commutator nonzero.")),
                    Paragraph(Text("The radial determinant is the determinant of the mass-squared matrix plus squared radius times the gradient matrix. For two ordered nonnegative squared radii, the normalized moment at the larger radius is strictly between zero and the normalized moment at the smaller radius. The normalized moment is twice the square of the independent commutator entry divided by the positive square root of the radial determinant.")),
                    Paragraph(Text("The mass assumptions force the second diagonal entry positive. Both diagonal factors in the radial determinant then increase strictly and stay positive. Comparing their products gives a strict determinant gap, which reverses the order after taking the reciprocal square root.")),
                    Paragraph(Text("The normalized moment corresponds to the scalar coefficient of the joint rest spectral measure after removing its common geometric factor. The measure itself and the phase-space normalization come from the separate field-theory calculation."))),
                DescribeRole.Theorem)
        ), []));
}
