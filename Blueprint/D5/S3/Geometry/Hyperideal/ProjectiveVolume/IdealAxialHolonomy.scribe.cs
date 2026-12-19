using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class IdealAxialHolonomyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered ideal null rays and the axial return obstruction.",
        H("Ordered ideal null rays and the axial return obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("seam-axial-translation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_axial_translation"),
                H("Reciprocal null scale is an axial rapidity translation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the split light-cone Lorentz form used here, suppose the isometry maps the two ordered null basis vectors to positive multiples with coefficients a,b. The scales satisfy ab=1 and multiply the respective null coordinates. For points with both null coordinates positive, the axial function (log p₊−log p₋)/2 changes by log a."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-seam-cycle"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_seam_cycle"),
                H("Actual ordered null-scale compositions multiply the measured factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each listed seam is a map preserving the split Lorentz bilinear form and both ordered ideal rays with measured positive scales. The forward composite multiplies each null coordinate by the product of its own scales. The normal-block behavior remains a separate geometric datum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-cycle-level-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_cycle_level_iff"),
                H("One nonzero measured null coordinate returns exactly when the ordered scale product is one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a list of ordered-null-ray seams and a point with nonzero first null coordinate, the composite returns that coordinate exactly when the product of the first positive scales is one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-quarter-turn-counterexample"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.four_quarter_turn_counterexample"),
                H("Four positive quarter rotations can close normally while carrying axial boost"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the explicit isometry (p₊,p₋,x,y)↦(2p₊,p₋/2,−y,x), four iterations fix the normal coordinates for every point and multiply the first null coordinate by 16. In particular the first coordinate of (1,1,0,0) does not return to one. This proves the local obstruction at an ideal edge; identifying its actual axial scale for a geometric carrier remains a separate task."))), DescribeRole.Theorem))));
}
