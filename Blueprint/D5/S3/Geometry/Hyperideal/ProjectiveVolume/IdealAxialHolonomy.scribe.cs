using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class IdealAxialHolonomyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ideal edge winding does not certify axial closure",
        H("Ideal edge winding does not certify axial closure"), Blocks(
            Describe.Lean(DescribeId.Create("ideal-axial-null-ray-scales"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_null_coordinates"),
                H("An actual Lorentz seam matching ordered null rays has reciprocal scales"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pairing the two null rays gives reciprocal scales. Pairing any physical point with each fixed ray reads its two transformed null coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ideal-axial-seam-translation"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_axial_translation"),
                H("The remaining null scale translates Cartesian Fermi rapidity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A common nonzero axial level removes the dilation; merely matching ideal ray labels does not."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ideal-axial-four-quarter-obstruction"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.four_quarter_boost"),
                H("Four positive quarter turns can leave a nontrivial axial return"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normal return is identity, yet the exact null scales multiply to sixteen and one-sixteenth. This is an explicit local model, not a claim about the corrected carrier."))), DescribeRole.Theorem))));
}
