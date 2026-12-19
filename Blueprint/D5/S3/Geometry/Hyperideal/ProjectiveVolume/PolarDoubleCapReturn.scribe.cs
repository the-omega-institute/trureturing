using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class PolarDoubleCapReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual perpendicular polar cap reflections and their pure longitudinal return.",
        H("Actual perpendicular polar cap reflections and their pure longitudinal return"),
        Blocks(
            Describe.Lean(DescribeId.Create("perpendicular-cap"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique"),
                H("Either oriented unit normal to the perpendicular cap gives the same reflection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the existing split null coordinate model, a unit spacelike normal with zero screen coordinates and orthogonal to the marked axis point at nonzero a gives the explicit cap reflection (a²v,u/a²,y,z)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cap-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude"),
                H("The two actual cap reflections compose to a pure null boost"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero endpoint parameters a,b and supplied perpendicular unit cap normals, the ordered actual reflections scale the two null coordinates by (b/a)² and its reciprocal and fix both screen coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rapidity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.double_cap_rapidity"),
                H("The actual ordered seam changes rapidity by twice the signed axial endpoint separation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive endpoint parameters the cap pair is an ordered null-ray seam in the existing Lorentz carrier. At every point with positive null coordinates its axial logarithmic coordinate changes by 2 log(b/a). The screen coordinates are fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("screen-commutes"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cap_pair_commutes"),
                H("The actual double cap word commutes with any screen-only map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pure longitudinal double-cap map commutes with every supplied screen map whose output depends only on the two original screen coordinates and leaves both null coordinates fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cayley"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cayley_cap_pair"),
                H("The actual cap pair fixes the Cayley block normalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With positive endpoints, nonzero conversion x, and the same two actual cap normals, the Cayley block on T,q reproduces the double-cap map on the null coordinates T+xq and T−xq. The parameter satisfies xL=tanh(log(b/a))."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("timelike-corridor"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike"),
                H("The homogeneous same-offset corridor remains timelike"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The linear crossing between two positive axis endpoints at a fixed screen vector of squared norm less than one has negative Lorentz square for every interpolation parameter in [0,1]."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-corridor-cut"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.normalized_corridor"),
                H("Normalized future unit corridor preserves every certified signed cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the positive endpoint and screen-radius conditions of the homogeneous corridor, divide its coordinates by the positive square root of the negative Lorentz square. This gives a future unit point and preserves all strict signed cut inequalities supplied at both homogeneous endpoints. Attaching the normal and endpoint data to the full carrier remains a separate task."))), DescribeRole.Theorem))));
}
