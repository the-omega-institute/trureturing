using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class PolarDoubleCapReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical polar double has a pure longitudinal return",
        H("The physical polar double has a pure longitudinal return"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-polar-cap-unique"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique"),
                H("Either oriented perpendicular polar normal determines the same reflection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the genuine axis null plane, a unit spacelike vector normal to the marked timelike endpoint is determined up to sign. The reflection in either choice fixes the literal polar cap, not just its image. It exchanges the two axial null coordinates with the exact cap scale and fixes the transverse screen."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cap-crossing-corridor"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike"),
                H("The fixed-sector corridor crosses between both actual polar caps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Work in a single corrected corner sector. Each nonincident wall is strict on the compact edge segment; choose a small transverse direction into both incident old walls. The endpoint cuts remain literal because the offset is transverse. The displayed identity keeps the whole homogeneous corridor timelike, while the second accompanying lemma propagates strict affine cuts along it. The assignment of the path to the marked double and actual sector incidence is written and independently replayed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-polar-double-axial-word"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude"),
                H("The actual two-cap word has no transverse twist"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Double by the pointwise polar identifications, so crossing each cap develops by its opposite-side reflection. The two reflections fix the common transverse screen exactly and multiply the first null coordinate by the square of the endpoint ratio. The accompanying length readout has hyperbolic cosine equal to the mixed Lorentz inner product; in increasing endpoint order, the axial displacement of the doubled word is twice that actual edge length. Pure axial transport commutes with the old turn supported on the screen."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-polar-cayley-length-calibration"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.cayley_reads_length"),
                H("The previous boost coordinate is fixed by the actual physical length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Cayley half-angle readout equals the hyperbolic tangent of actual endpoint length. In the previous commuting boost normalization the scale is the tangent of half the mean owner angle, so their quotient is the unique finite-angle parameter. It is not an exact constant two away from the cusp. This result supplies the polar word for the locally admitted corrected carrier, not a global developing atlas or general CFMP solution."))), DescribeRole.Theorem))));
}
