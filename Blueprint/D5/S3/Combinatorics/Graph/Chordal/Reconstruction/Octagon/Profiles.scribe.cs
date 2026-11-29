using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon;

internal sealed class OctagonProfilesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact gain profiles give unit triangle curls at every height of the binary octagon construction.",
        H("Octagon gain profiles"),
        Blocks(
            Result("turn", "turn", "Child headings",
                "The false child turns by two octagon directions and the true child turns by seven.",
                DescribeRole.Definition),
            Result("old-cross", "oldCross", "Old edges across the children",
                "At the common ancestor of two distinct leaves, the gain from the false side to the true side uses the next bit of each leaf. At height one the next bits are ignored.",
                DescribeRole.Definition),
            Result("spoke", "spoke", "Old-to-ancestor spokes",
                "In the ancestor's frame the spoke from a descendant leaf uses the first two bits below that ancestor. At height one only the first bit matters.",
                DescribeRole.Definition),
            Result("link", "link", "Carrying edges",
                "The outward link equals the heading normal times the projection coefficient, plus a tangent correction. The correction comes from the difference of the parent third-harmonic vector and the rotated child third-harmonic vector.",
                DescribeRole.Definition),
            Paragraph(Text("Write h for the square root of two minus one. Above height two the old-edge and spoke rows are affine in z, the power of minus h with exponent height minus three. For height at least four the preceding-height rows use z divided by minus h. The harmonic recurrence has fixed point minus h divided by the square root of two, so the link row is affine in z as well.")),
            Paragraph(Text("For height at least four, the parameter stays between minus h and h squared. These are the height-four and height-five parameters. Each signed facet inequality follows throughout the interval from its two endpoint inequalities. At heights one through three the rows are checked directly. All comparisons use rational coefficients of one and the square root of two. When the coefficients have opposite signs, comparison of their squared magnitudes decides the sign.")),
            Result("old-cap", "oldCross_cap", "Old-edge cap",
                "At every positive height each old edge crossing the two children has norm at most one."),
            Result("spoke-cap", "spoke_cap", "Spoke bound",
                "At every positive height each spoke has norm at most two."),
            Result("spoke-cross", "triangle_spoke_cross_cap", "Old leaves in different children",
                "The old edge from the false child to the true child plus the true spoke minus the false spoke has norm at most one."),
            Result("spoke-same", "triangle_spoke_same_cap", "Old leaves separating one level lower",
                "At height at least two, the rotated child old edge plus the difference of the two parent spokes has norm at most one."),
            Result("old-left", "triangle_old_left_cap", "Two old leaves on the false side",
                "At height at least two, add the rotated false-child edge to the crossing edge from the middle leaf, then subtract the crossing edge from the first leaf. The curl has norm at most one."),
            Result("old-right", "triangle_old_right_cap", "Two old leaves on the true side",
                "At height at least two, add the rotated true-child edge to the crossing edge into the middle leaf, then subtract the crossing edge into the last leaf. The curl has norm at most one."),
            Result("link-triangle", "triangle_link_cap", "A parent, a child and a common leaf",
                "At height at least two, the parent spoke minus the rotated child spoke plus the outward link has norm at most one."),
            Result("link-contact", "link_contact", "Contact on carrying edges",
                "The signed normal of the outgoing heading pairs with its link gain to give the projection coefficient. The tangent correction is orthogonal to this normal."),
            Result("heading-conservation", "normal_split", "Heading conservation",
                "The incoming normal is the sum of the quarter-turn normal and the minus-eighth-turn normal weighted by the square root of two."),
            Result("terminal", "spoke_one", "Terminal link",
                "At height one the outward link is the negative of the corresponding old-to-fresh spoke."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        string paragraph, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(paragraph))), role);
}
