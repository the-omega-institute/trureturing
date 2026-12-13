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
                    + "In the formula, aᵢ is the number of elementary triangles in piece i.")),
                Paragraph(Text(
                    "The four areas sum to 6n². For even n the total is divisible by four, which rules out "
                    + "four integer areas taking both of two consecutive values. At n = 1 an admissible "
                    + "partition would contain two congruent unit triangles. For odd n ≥ 3, defect one "
                    + "forces two pieces at each of the neighboring areas (3n² − 1)/2 and (3n² + 1)/2.")),
                Paragraph(Text(
                    "The full-chord case uses the chord-cap area x² − n² and the residues of 2x² modulo five. "
                    + "For a central chord with transverse cuts on both sides, near equality of area would force "
                    + "congruent parallelograms. Without a full chord, total turn and incidence counts force "
                    + "either two interior junctions joined by one edge or three interior junctions joined in a triangle. "
                    + "The actual cells yield the two-Y or Y-and-T regions in the first case and a pinwheel in the second. "
                    + "The area and congruence constraints exclude defect one in each form.")),
                Paragraph(Text(
                    "This settles the defect-one clause of Section 10, question (2). "
                    + "The characterization of the side lengths attaining defect two is a separate question."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-four-piece-defect-one"), ResolutionKind.Proved)))));

    private static Formula DefectFormula()
    {
        var i = F.Id("i");
        var area = new Formula.Subscript(F.Id("a"), i);
        return Seq(
            new Formula.Subscript(Seq(Operatorname, Grp(F.Id("max"))), i), area,
            Sp, Minus, Sp, new Formula.Subscript(Seq(Operatorname, Grp(F.Id("min"))), i), area,
            Sp, Neq, Sp, D(1));
    }
}
