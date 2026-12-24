using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class DevelopedEdgeAtlasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coverage, collision and quotient topology in a full-turn edge development.",
        H("Coverage, collision and quotient topology in a full-turn edge development"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-angle-development"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.positive_angle_development"),
                H("Positive sector angles summing to 2π cover the angular circle with only seam collisions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n>0 and n positive angles of sum 2π, the cumulative boundaries give closed consecutive sectors covering [0,2π]. Two distinct ordered sectors can share a direction only at adjacent common boundaries or at the closing 0 and 2π seam. The case n=1 has no distinct sectors, and its own endpoints still identify."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("angular-fibers"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_fibers"),
                H("Exact direction fibers consist of equal angles or the closing endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For strictly increasing sector bounds with b(0)=0 and b(n)=2π, equal developed directions are equivalent to equal angle representatives or to the pair 0 and 2π in either order. This includes equality within one sector and its possible closing seam."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("angular-developed-chart"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_developed_chart"),
                H("The closed angular sector quotient is homeomorphic to the angular circle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite family of compact closed sectors given by cumulative positive angles of total 2π develops continuously onto the parameterized circle in the plane. Quotient by equality of developed directions gives a homeomorphism onto that circle. The exact angle fibers are as described above. For a spatial edge chart, radius zero collapses all angles at fixed axial coordinate. The actual spatial patches, exact seam and axis fibers, inactive support margins, polar cap thresholds, and saturation in the original carrier quotient still require geometric verification."))), DescribeRole.Definition))));
}
