using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class LorentzFaceSeamDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired Lorentz face and polar seam",
        H("Paired Lorentz face and polar seam"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-lorentz-seam-matched-tangent-gram"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.matchedForm"),
                H("Matching Gram entries determine the entire tangential metric"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand each tangent vector in the literal matched basis. Both bilinear evaluations become the same double sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-lorentz-seam-signed-normal-inverse"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.glue_inverse"),
                H("The reverse seam is the exact inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tangential factor is inverted by the reverse face match and the signed normal coordinate changes sign twice."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-lorentz-seam-unique-isometry-polar-cut"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.face_seam"),
                H("The unique signed-normal extension preserves the full ambient Gram form and normalized polar cuts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the actual Lorentz model, the matched vertices lie in the orthogonal complement of the unit side normal. The unique extension to the ambient space maps that normal to the negative of the target outward normal. It preserves every matched polar functional after timelike normalization, so the matched cut signs and face-polar intersections are preserved.")),
                    Paragraph(Text("This is a local seam extension with supplied face frames and unit normals. It does not assemble an edge return, a global quotient atlas, a volume-variation formula or a solution of the full CFMP problem."))), DescribeRole.Theorem))));
}
