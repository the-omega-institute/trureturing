using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CuspAnnulusReturnResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ideal cusp return and horosphere width",
        H("Exact ideal cusp return and horosphere width"), Blocks(
            Describe.Lean(DescribeId.Create("cusp-mirror-isometry"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.cuspMirror_isometry"),
                H("Cusp reflection preserves the Lorentz form"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact reflected vectors preserve their Lorentz bilinear pairing for either unit real sign."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-mirror-ray"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.cuspMirror_fixes_ray"),
                H("The literal ideal ray is fixed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unnormalized ideal ray is itself fixed by each cusp reflection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-mirror-screen"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.cuspMirror_screen"),
                H("Exact reflected screen coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three screen or axial readings obey the reflection equations in both signs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-signed-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.exact_cusp_return"),
                H("The ordered cusp pair iterates by an exact shear"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either sign the full iterated physical pair fixes the ideal ray and the two transverse readings and translates the remaining coordinate as stated."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-normalized-width"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.normalized_cusp_translation"),
                H("The normalized horosphere return has exact width count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At nonzero height the normalized coordinates and translation divided by twice the height follow from the actual cusp return."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-null-tangent"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.null_tangent_pairing"),
                H("Null-level tangent pairing is Euclidean with exact scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Lorentz pairing on the null-level tangent plane has the explicit half-scaled screen expression."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-return-future-unit"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.cusp_return_future_unit"),
                H("The signed cusp return preserves the actual future unit sheet"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Lorentz isometry preserves the unit norm, and the unchanged positive cusp height forces the returned time coordinate to remain positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cusp-return-hyperbolic-cosine"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual.cusp_return_hyperbolic_cosine"),
                H("Actual unit-sheet ambient distance cosine of a signed cusp return"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either ordered sign the exact Lorentz isometry and screen return yield the ambient hyperboloid cosine from the number of pairs and the original height. For future unit sheet points this is the intrinsic hyperbolic distance cosine."))), DescribeRole.Theorem))));
}
