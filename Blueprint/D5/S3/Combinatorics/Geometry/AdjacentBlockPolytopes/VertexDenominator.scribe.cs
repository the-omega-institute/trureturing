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
                "Problem 5 asks which compression and Gorenstein results survive for periodic or finite-alphabet capacities. The question uses equal nonnegative blocks of size a ≥ 1 on paths with m ≥ 2 or labeled cycles with m ≥ 3. The linked results apply the geometric and counting conclusions to arbitrary finite words with positive real capacities on the active edges. The arithmetic classifications use positive rational capacities.")),
            Paragraph(Text(
                "The surviving height compression counts actual lattice points at each nonnegative integer dilation q. With H at least all active floored thresholds, the height states are 0 through H. Each transition at edge e admits r+s ≤ floor(q bₑ) and weights the destination s by the number of weak compositions into a parts. The ordered path product uses the initial weight row and the all-ones column. The cyclic trace includes the closing edge and counts labeled cycles.")),
            Paragraph(Text(
                "At fixed dilation, each residue of a nonempty periodic word has rational edge-length series with denominator det(I−yᵖM), where M is the period product and p the period length. Summing over all words on a finite labeled alphabet gives denominator det(I−yA), where A is the sum of its letter transitions. Both denominators have constant coefficient one. Paths start at one edge and cycles at three. A single infinite word over capacities 1 and 2 can have a nonrational path-prefix series at block size and dilation one.")),
            Paragraph(Text(
                "Terminal path bounds remain. Another edge remains precisely when its capacity is less than the sum of its two neighbors. The retained bounds and coordinate nonnegativity give the facets. The codegree is floor(2a/min bₑ)+1. At positive integer shift c, the interiors of the integer dilates translate from the closed lattice sets exactly with center one and c uₑ = 2a vₑ + 1 for every retained reduced capacity uₑ/vₑ. The rational vertex denominator and the ordinary lattice case are given below. General rational h-star symmetry, unimodality and gamma-nonnegativity, exact Ehrhart quasiperiods, and rational-dilate gradings are separate questions.")),
            Node("hull", "Lattice convex hull", "latticeAt_iff_convexHull",
                "A dilation is the convex hull of finitely many integer points exactly when every extreme point has integral coordinates. Boundedness makes the integral extreme set finite."),
            Node("denominator", "Exact denominator", "latticeAt_iff_denominator_dvd",
                "A positive integer dilation has integral vertices exactly when its scale is a multiple of the denominator. The denominator is the least common multiple of the retained rational denominators. It doubles when all cyclic edges are retained, the number of blocks is odd, the all-tight scaled heights are feasible, and the total scaled capacity is odd. The bound on every retained edge is attained at an extreme point of its exposed face."),
            Node("gorenstein", "Ordinary lattice Gorenstein classification", "latticeGorenstein_iff",
                "A polytope is lattice Gorenstein exactly when all retained capacities equal a positive divisor of twice the block size plus one and the retained graph avoids the full odd cycle. For a full odd cycle and this constant capacity, half that capacity in every block is a feasible nonintegral vertex height.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("jiang-yang-zhong-2026-periodic-block-capacities"),
                    ResolutionKind.Proved,
                    additionalMembers:
                    [
                        Member("RetainedEdges.mem_polytope_iff_retained"),
                        Member("RetainedEdges.edge_redundant_iff"),
                        Member("FacetDimension.retained_face_finrank"),
                        Member("FacetDimension.coordinate_face_finrank"),
                        Member("IntegerTranslation.integerTranslation_iff"),
                        Member("RetainedEdges.exists_retained_minimum"),
                        Member("IntegerTranslation.codegree_eq"),
                        Member("IntegerTranslation.translation_is_codegree"),
                        Member("IntegerTranslation.integralCapacity_translation_iff"),
                        Member("VertexDenominator.latticeAt_iff_denominator_dvd"),
                        Member("HeightFibers.card_heightFiber"),
                        Member("HeightFibers.card_dilate_eq_heightSum"),
                        Member("WordTransfer.card_path_dilate"),
                        Member("WordTransfer.card_cycle_dilate"),
                        Member("PeriodicTransfer.periodic_residue_rational"),
                        Member("PeriodicTransfer.coeff_pathResidue"),
                        Member("PeriodicTransfer.coeff_cycleResidue"),
                        Member("PeriodicTransfer.coeff_periodicResidue_other"),
                        Member("AlphabetTransfer.alphabet_path_cycle_rational"),
                        Member("AlphabetTransfer.coeff_alphabetPathSeries"),
                        Member("AlphabetTransfer.coeff_alphabetCycleSeries"),
                        Member("PrefixNonrational.exists_nonrational_binaryPrefix")
                    ]))),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights")),
         DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation"))]));

    private static DeclarationHandle Member(string suffix) => DeclarationHandle.Create(Group + suffix);

    private static DocumentBlock Node(string id, string title, string name, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("adjacent-block-vertexdenominator-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem, resolution);
}
