using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class VertexDenominatorDocument : IScribeDocumentDefinition
{
    private const string Group = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/";
    private const string Prefix = Group + "VertexDenominator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Retained capacities determine the exact denominator and the ordinary lattice Gorenstein class.",
        H("Vertex denominator and lattice Gorensteinness"),
        Blocks(
            Paragraph(Text(
                "Problem 5 asks which compression and Gorenstein results survive for periodic or finite-alphabet capacities. The question uses equal nonnegative blocks of size a ≥ 1 on paths with m ≥ 2 or labeled cycles with m ≥ 3. This is a partial answer. The linked results apply the geometric and counting conclusions to arbitrary finite words with positive real capacities on the active edges. The arithmetic classifications use positive rational capacities. The one-block simplex and nonpositive active capacities are outside these domains.")),
            Paragraph(Text(
                "The surviving height compression counts actual lattice points at each nonnegative integer dilation q. With H at least all active floored thresholds, the height states are 0 through H. Each transition at edge e admits r+s ≤ floor(q bₑ) and weights the destination s by the number of weak compositions into a parts. The ordered path product uses the initial weight row and the all-ones column. The cyclic trace includes the closing edge and counts labeled cycles.")),
            Paragraph(Text(
                "At fixed dilation, each residue r of a nonempty period of p thresholds has rational edge-length series with common visible denominator det(I−yᵖM), where M is the period product. The labeled cycle closes the fixed-phase prefix of kp+r edges, including its terminal prefix factor for r≠0. Residue zero closes whole periods. Summing independently over all words on a finite labeled alphabet gives common visible denominator det(I−yA), where A is the sum of its letter transitions. Both denominators have constant coefficient one and may have cancellations. Paths start at one edge and cycles at three. A single infinite word over capacities 1 and 2 can have a nonrational path-prefix series at block size and dilation one.")),
            Paragraph(Text(
                "Terminal path bounds remain. Another edge remains precisely when its capacity is less than the sum of its two neighbors. The retained bounds and coordinate nonnegativity give the facets. The codegree is floor(2a/min bₑ)+1. At positive integer shift c, the interiors of the integer dilates translate from the closed lattice sets exactly with center one and c uₑ = 2a vₑ + 1 for every retained reduced capacity uₑ/vₑ. The rational vertex denominator and the ordinary lattice case are given below. The count-level compression is settled in these domains. The paper's full-state matrix intertwining, special characteristic-polynomial and coefficient recursions, uniform cyclic logarithmic derivative and paper-specific numerator identities, and general Ehrhart reciprocity and lattice h-star consequences remain open here. The common-capacity stable-set identification also needs its own hypotheses. Rational h-star symmetry, unimodality and gamma-nonnegativity, exact Ehrhart quasiperiods, and rational-dilate gradings remain separate.")),
            Node("hull", "Lattice convex hull", "latticeAt_iff_convexHull",
                "For positive active real capacities at any nonnegative integer dilation, the dilate is the convex hull of finitely many integer points exactly when every extreme point has integral coordinates. Boundedness makes the integral extreme set finite."),
            Node("denominator", "Exact denominator", "latticeAt_iff_denominator_dvd",
                "For positive active rational capacities and positive block size, a positive integer dilation has integral vertices exactly when its scale is a multiple of the denominator. Let D₀ be the least common multiple of the retained reduced denominators. The denominator is 2D₀ exactly when all cyclic edges are retained, the number of blocks is odd, the all-tight heights at scale D₀ are nonnegative, and the sum of the scaled capacities D₀ bₑ is odd. Otherwise it is D₀. The bound on every retained edge is attained at an extreme point of its exposed face."),
            Node("gorenstein", "Ordinary lattice Gorenstein classification", "latticeGorenstein_iff",
                "For positive active rational capacities and positive block size, the polytope is lattice Gorenstein (integral vertices and integer-dilate translation) exactly when all retained capacities equal a positive integer divisor of twice the block size plus one and the retained graph avoids the full odd cycle. For a full odd cycle and this constant capacity, half that capacity in every block is a feasible nonintegral vertex height.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights")),
         DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-vertexdenominator-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
