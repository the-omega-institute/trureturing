using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.Roldan.FourPiece;

internal sealed class RoldanFourPieceLowerBoundDocument : IScribeDocumentDefinition
{
    private const string TheoremGid =
        "D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/roldan2026taeuberarp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A chord-discrepancy lower bound for four-piece triangular-lattice hexagon partitions.",
        H("The four-piece chord-defect lower bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("roldan-four-piece-defect-lower-bound"),
            DeclarationHandle.Create(TheoremGid),
            H("A four-piece analogue of Corollary 5.2"),
            StatementSource.FromAuthor(Disp(BoundFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let n ≥ 2 be an integer. Partition the regular side-n triangular-lattice hexagon "
                    + "into four nonempty pieces, assigning each elementary triangle to exactly one piece. "
                    + "The closed realization of each piece is convex, and distinct pieces are noncongruent "
                    + "under plane isometries, including reflections. In the formula, Partitions(n,p) imposes "
                    + "the cell partition and convexity conditions, and Noncongruent(p) imposes pairwise "
                    + "noncongruence. Area counts elementary triangles, and Δ(p) is the largest area minus "
                    + "the smallest among the pieces of p.")),
                Paragraph(Text(
                    "The chord discrepancy δ₄(n) is the minimum of |2x² − 5n²| over integers n < x < 2n. "
                    + "The interval contains n + 1. Lean represents the ceiling of 2δ₄(n)/3 by "
                    + "the integer quotient (2δ₄(n) + 2)/3.")),
                Paragraph(Text(
                    "The four areas sum to 6n². Summing the three differences of a fixed area Aᵢ "
                    + "from the other areas gives |4Aᵢ − 6n²| ≤ 3Δ. If Δ < n, this puts every area "
                    + "strictly between n² and 3n².")),
                Paragraph(Text(
                    "A partition with Δ < n has a full interior chord. In its absence, the lattice interface "
                    + "counts give two Y-junctions, a Y- and T-junction pair, or a pinwheel. In the two-Y "
                    + "case a nonzero diagonal shift of the two wedge profiles gives an area gap greater "
                    + "than n, and aligned profiles give reflected pieces. The intact Y-and-T wedges have "
                    + "either a gap at least n or a reflection symmetry. In a pinwheel, the central area "
                    + "forces positive offsets and bounds each pair sum by n strictly. Comparing the "
                    + "exterior areas from the smallest offset gives a gap at least 2n for unequal offsets. "
                    + "Equal offsets give congruent exterior pieces by rotation.")),
                Paragraph(Text(
                    "Normalize the full chord to y = k with 0 ≤ k < n. A single lower piece would have "
                    + "area at least 3n². A single upper piece is an off-center cap because its area is "
                    + "strictly below 3n². In a two-plus-two split, the upper area is at least 3n² − Δ, "
                    + "which forces k = 0 by the cap area formula. Each half is then split by a lattice line. "
                    + "A transverse cut either leaves a triangle of area at most n² or gives a parallelogram "
                    + "whose area is a multiple of 2n. Two such parallelograms must have equal area and "
                    + "are congruent. A parallel cut in one half therefore gives an off-center cap.")),
                Paragraph(Text(
                    "The resulting cap is an actual labelled piece after a hexagon symmetry. Its area is "
                    + "x² − n² with x = 2n − k for the cap level 0 < k < n. The area difference estimate "
                    + "gives 2|2x² − 5n²| ≤ 3Δ and hence 2δ₄(n) ≤ 3Δ. When Δ ≥ n the side length gives "
                    + "the bound directly."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-four-piece-defect-bound"),
                ResolutionKind.Proved)))));

    private static Formula BoundFormula()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var labels = Seq(Operatorname, Grp(F.Id("Fin")), Open, D(4), Close);
        var pieceType = Seq(
            Open, Operatorname, Grp(F.Id("Finset")), Open, Mathrm, Grp(F.Id("Cell")), Close, Close,
            Caret, Grp(labels));
        var discrepancy = Seq(new Formula.Subscript(DeltaLower, D(4)), Open, n, Close);
        var quotient = new Formula.Floor(
            new Formula.Fraction(Seq(D(2), discrepancy, Sp, Plus, Sp, D(2)), D(3)));
        return Seq(
            Forall, Sp, n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Comma, Quad, Sp,
            p, Sp, InMacro, Sp, pieceType, Comma, Quad, Sp,
            Open, D(2), Sp, Le, Sp, n, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Partitions")), Open, n, Comma, Sp, p, Close, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Noncongruent")), Open, p, Close, Close, Sp, Longrightarrow, Sp,
            Operatorname, Grp(F.Id("min")), Open, n, Comma, Sp, quotient, Close, Sp, Le, Sp,
            Delta, Open, p, Close);
    }
}
