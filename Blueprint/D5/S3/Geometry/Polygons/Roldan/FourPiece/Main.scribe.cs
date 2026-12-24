using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.Roldan.FourPiece;

internal sealed class RoldanFourPieceDocument : IScribeDocumentDefinition
{
    private const string TheoremGid =
        "D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/roldan2026taeuberarp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The defect-one exclusion for four-piece triangular-lattice hexagon partitions.",
        H("Four pieces cannot have defect one"),
        Blocks(Describe.Lean(
            DescribeId.Create("roldan-four-piece-defect-one"),
            DeclarationHandle.Create(TheoremGid),
            H("The defect-one clause of Roldán's four-piece question"),
            StatementSource.FromAuthor(Disp(DefectFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "For every positive integer n, take a side-n regular hexagon tiled by elementary lattice triangles. "
                    + "An admissible partition assigns each triangle to exactly one of four nonempty pieces. "
                    + "The union of the closed triangles in each piece is convex, and the four pieces are pairwise "
                    + "noncongruent under Euclidean plane isometries, including reflections. "
                    + "In the formula, Partitions(n,p) imposes the cell partition and convexity conditions, "
                    + "Noncongruent(p) imposes the pairwise isometry condition, and aᵢ counts the cells in piece i.")),
                Paragraph(Text(
                    "The four areas sum to 6n². For even n the total is divisible by four, which rules out "
                    + "four integer areas taking both of two consecutive values. At n = 1 an admissible "
                    + "partition would contain two congruent unit triangles. For odd n ≥ 3, defect one "
                    + "forces two pieces at each of the neighboring areas (3n² − 1)/2 and (3n² + 1)/2.")),
                Paragraph(Text(
                    "For odd n ≥ 3, assume defect one and a full interior lattice chord, each point of which "
                    + "belongs to two distinct pieces. By lattice symmetry the chord lies on y = k with 0 ≤ k < n. "
                    + "The pieces on each side cover that side. A single upper piece would be a cap of area x² − n² "
                    + "with x = 2n − k, excluded by the residues of 2x² modulo five. A single lower piece would "
                    + "have area at least 3n², above either allowed area. Thus each side contains two pieces. "
                    + "The upper pair needs total area at least 3n² − 1, and the cap area forces k = 0.")),
                Paragraph(Text(
                    "The two nonempty, cell-disjoint convex pieces covering the closed upper half are the regions "
                    + "on either side of a lattice line. A parallel cut gives another forbidden upper cap. "
                    + "After reflection if needed, a transverse cut lies on x = t with −n < t < n. "
                    + "For t ≤ 0 the lower-x piece is a parallelogram of area 2n(n + t), but defect one excludes "
                    + "areas divisible by n. For t > 0 the upper-x piece is a triangle of area (n − t)² ≤ n², "
                    + "but defect one requires each piece to have area greater than n². The chord contradiction "
                    + "uses the partition and area premises alone.")),
                Paragraph(Text(
                    "Without a full chord, total turn and incidence counts force "
                    + "either two interior junctions joined by one edge or three interior junctions joined in a triangle. "
                    + "The actual cells yield the two-Y or Y-and-T regions in the first case and a pinwheel in the second. "
                    + "The area and congruence constraints exclude defect one in each form.")),
                Paragraph(Text(
                    "This settles the defect-one clause of Section 10, question (2). "
                    + "The characterization of the side lengths attaining defect two is a separate question."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-four-piece-defect-one"),
                ResolutionKind.Proved)))));

    private static Formula DefectFormula()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var i = F.Id("i");
        var area = new Formula.Subscript(F.Id("a"), i);
        var labels = Seq(Operatorname, Grp(F.Id("Fin")), Open, D(4), Close);
        var pieceType = Seq(
            Open, Operatorname, Grp(F.Id("Finset")), Open, Mathrm, Grp(F.Id("Cell")), Close, Close,
            Caret, Grp(labels));
        return Seq(
            Forall, Sp, n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Comma, Quad, Sp,
            p, Sp, InMacro, Sp, pieceType, Comma, Quad, Sp,
            Open, D(0), Sp, Lt, Sp, n, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Partitions")), Open, n, Comma, Sp, p, Close, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Noncongruent")), Open, p, Close, Close, Sp, Longrightarrow, Sp,
            new Formula.Subscript(Seq(Operatorname, Grp(F.Id("max"))), i), area,
            Sp, Minus, Sp, new Formula.Subscript(Seq(Operatorname, Grp(F.Id("min"))), i), area,
            Sp, Neq, Sp, D(1));
    }
}
