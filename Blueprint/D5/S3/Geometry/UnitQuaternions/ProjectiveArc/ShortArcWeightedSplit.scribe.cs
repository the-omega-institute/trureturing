using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ProjectiveArc;

internal sealed class ShortArcWeightedSplitDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At a fixed interior separation the inner and outer splits determine all minimizing lifts.",
        H("The weighted short-arc split at fixed separation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-middle-short-arc-split"),
                DeclarationHandle.Create(Module + ".fixed_middle_short_arc_split_3432"),
                H("The minimizing lifts for the two pins"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take orthonormal I,J, pins A = (3I + 4J)/5 and B = (-3I + 4J)/5, "
                    + "and tangent F = (-4I + 3J)/5. Let q(t) = cos(t)A + sin(t)F and δ = arccos(7/25). "
                    + "For 0 < d < δ, let x be the weighted split with weights l,r at length δ − d and "
                    + "let s be the split with weights a,b at length d. The four split weights are positive "
                    + "and the middle weight η is nonnegative. The minimum at separation d is "
                    + "C(a,b;d) + η sin² d + C(l,r;δ − d). It is attained exactly at the independent "
                    + "signs of v = q(x), u = q(x + s) and w = q(x + d), in that order along the arc."))),
                DescribeRole.Theorem))));
}
