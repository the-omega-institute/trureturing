using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class MinimumDegreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two is the least degree at which every filled meridian fixes the full address algebra",
        H("Two is the least degree at which every filled meridian fixes the full address algebra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein-minimum-branched-degree"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDegree.minimum_cover_degree"),
                H("The least degree of full extension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a degree-one gluing the unique sheet closes after one trip around a vertex and the original half-turn obstructs extension. The degree-two cell gluing closes only after an even number of trips around each vertex. Those powers fix the complete rational address algebra."))),
                DescribeRole.Theorem))));
}
