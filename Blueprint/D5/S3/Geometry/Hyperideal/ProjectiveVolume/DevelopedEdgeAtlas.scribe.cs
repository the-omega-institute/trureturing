using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class DevelopedEdgeAtlasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coverage, collision and quotient topology in a full-turn edge development.",
        H("Coverage, collision and quotient topology in a full-turn edge development"),
        Blocks(
            Describe.Lean(DescribeId.Create("inactive-faces-drop"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.inactive_faces_drop"),
                H("Strict inactive faces drop locally in the developing halfspace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite family of continuous-within real face functions at a point, suppose every inactive face is strictly positive. In a neighborhood relative to the supplied domain, requiring all faces to be nonnegative is equivalent to requiring only the active faces to be nonnegative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-angle-development"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.positive_angle_development"),
                H("Positive sector angles summing to 2π cover the circle with only seam collisions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n>0 let angle(i)>0 for i<n and their finite sum be 2π. Cumulative boundaries define closed consecutive angular sectors and cover the interval from 0 to 2π. If two distinct ordered sectors have equal sine and cosine directions, their points coincide at the common boundary of adjacent sectors or at the first-last boundary 0 and 2π. This uses the strict monotonicity derived from actual positive angles."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compact-developed-chart"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.compact_developed_chart"),
                H("Exact seam fibers give a compact quotient chart"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite union of compact patches, if the continuous development onto a Hausdorff target is surjective and its fibers are exactly the prescribed seam equivalence relation, the patch quotient is homeomorphic to the target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("truncation-cap-sign"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.truncation_cap_sign"),
                H("The normalized polar threshold is an axial plane"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the cylindrical hyperboloid coordinates, the specified expression for the truncation cap has nonnegative value exactly when z≥z₀."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("saturated-chart-open"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.saturated_chart_open"),
                H("Saturated open chart interiors descend to open subsets of the original quotient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any quotient map, the image of an open set saturated along that map is open. A geometric local chart still needs construction of the actual developed patches and verification of the saturation, exact fiber and boundary matching conditions."))), DescribeRole.Theorem))));
}
