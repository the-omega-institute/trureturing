using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class CyclicSixAxisMarginDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp squared projection margin for the cyclic six-axis family on the whole real sphere.",
        H("Exact margin of the cyclic six-axis family"),
        Blocks(
            Node("axes", "axis", "The signed cyclic axes",
                "For a real parameter r, use (1,r,0), (1,-r,0), (0,1,r), (0,1,-r), (r,0,1), and (-r,0,1), in this order. Each has squared Euclidean norm 1+r squared. The parameter r=2 gives the axes of Chapter 9 of Quantum Geometry.",
                DescribeRole.Definition),
            Node("score", "score", "The squared projection score",
                "For the absolute coordinates (a,b,c) of any vector, put M=max(a+rb,b+rc,c+ra). The score is M squared divided by 1+r squared.",
                DescribeRole.Definition),
            Node("score-maximum", "score_isGreatest", "The score is the largest squared normalized projection",
                "For every r at least zero and every vector in real Euclidean three-space, the score equals one of the six squared inner products with the normalized axes and bounds all six from above. Each signed pair reduces to the square of its absolute-coordinate linear form. Dividing by the common squared axis norm gives the score.",
                DescribeRole.Theorem),
            Node("margin", "margin", "The exact margin formula",
                "Write N=r squared+(r-1) squared. The margin is the lesser of (1+r) squared divided by 3 times (1+r squared), and r to the fourth divided by (1+r squared) times N. These expressions are the scores of the diagonal and plane orbits, respectively.",
                DescribeRole.Definition),
            Node("diagonal", "Diagonal", "The diagonal orbit",
                "The three absolute coordinates are equal. On the unit sphere this gives the eight independent sign choices in (1,1,1) divided by the square root of 3.",
                DescribeRole.Definition),
            Node("plane", "Plane", "The plane orbit",
                "The absolute coordinates are a cyclic rotation of (r,r-1,0) divided by the square root of N. For r>1 this gives twelve directions, obtained by signing the two nonzero coordinates independently. At r=1 the orbit consists of the six signed coordinate directions.",
                DescribeRole.Definition),
            Node("orbit-witnesses", "orbit_witnesses", "Both candidates are realized on the sphere",
                "For each r at least one, the positive diagonal representative and the nonnegative plane representative are unit vectors. Their respective scores are (1+r) squared divided by 3 times (1+r squared), and r to the fourth divided by (1+r squared) times N, including when the orbit does not attain the minimum.",
                DescribeRole.Theorem),
            Node("exact-margin", "exact_margin", "The minimum and all attaining directions",
                Blocks(
                    P("For every real r at least one the stated margin is the attained minimum over the whole unit sphere. Equality holds exactly on the plane orbit for r below the golden ratio and exactly on the diagonal orbit for r above it. Both orbits attain the minimum at the golden ratio."),
                    P("Divide the absolute coordinates of a unit vector by their positive maximum form M. The scaled point lies where all three cyclic forms are at most one. Rotate the least coordinate to the third slot, call it c, and let t=1-(1+r)c. If t is zero the point is the common diagonal vertex. Otherwise the point is a convex combination of the diagonal vertex and the plane point ((a-c)/t,(b-c)/t,0), with plane weight t. The squared Euclidean norm is strictly below the same combination of squared norms whenever both weights are positive, since the two points have distinct third coordinates."),
                    P("On the plane the constraints give a in [0,1/r] and b in [0,(1-a)/r]. The deficit between the squared norm at the upper endpoint a=1/r and the squared upper envelope at a is the product of (1/r-a) and ((1+1/r squared)a+(r-1) squared/r cubed). Thus equality in the plane requires the upper endpoint with b=(1-a)/r, or the other endpoint when r=1, which is in the same cyclic orbit. Undoing the scaling gives the two stated unit directions. Clearing positive denominators in the two candidate scores reduces their order to the sign of (r squared-r-1)(r squared-r+1). The second factor is positive and the first switches sign at the golden ratio on this domain.")),
                DescribeRole.Theorem),
            Node("optimum", "golden_ratio_optimum", "The unique best parameter within the family",
                Blocks(
                    P("The golden ratio is the unique maximizer on r at least one. Its margin is (5+2 times the square root of 5)/15. On the plane branch, set s=1/r. The reciprocal is 1+(1-s(1-s)) squared, which strictly decreases as r increases to the golden ratio, since s stays above one half. On the diagonal branch, the ratio (1+r) squared/(1+r squared) strictly decreases for r greater than one."),
                    P("For the classical antipodal six-axis icosahedral covering, see Fowler, Tarnai and Gáspár, From circle packing to covering on a sphere with antipodal constraints, DOI 10.1098/rspa.2002.0990. The real-parameter score and equality classification above describe the specified cyclic family.")),
                DescribeRole.Theorem),
            Node("strict-cover", "strict_cap_cover_iff", "The strict 45-degree covering interval",
                "For r at least one, every real unit vector has squared projection strictly greater than one half onto some normalized axis exactly when r is strictly between 1 and 2 plus the square root of 3. Both candidate scores must exceed one half. The plane inequality is equivalent to r>1 and the diagonal inequality to r<2+the square root of 3. Since the minimum is attained, equality at either endpoint leaves an uncovered direction.",
                DescribeRole.Theorem),
            Node("chapter-nine", "chapter_nine_margin", "The sharp Chapter 9 margin",
                "At r=2 the axes agree in order with the rational six axes. Their sharp score is three fifths, and the minimum occurs precisely at the eight signed diagonal directions. The strict 45-degree threshold is one half.",
                DescribeRole.Theorem))));

    private static DocumentBlock P(string prose) => Paragraph(Text(prose));

    private static DocumentBlock Node(string id, string declaration, string title,
        string prose, DescribeRole role) => Node(id, declaration, title, Blocks(P(prose)), role);

    private static DocumentBlock Node(string id, string declaration, string title,
        BlockSequence prose, DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            prose, role);
}
