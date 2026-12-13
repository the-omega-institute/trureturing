using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo;

internal sealed class RoldanFourPiecePellNecessityDocument : IScribeDocumentDefinition
{
    private const string TheoremGid =
        "D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.pell_of_defect_two";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The necessary Pell condition for defect two in four-piece hexagon partitions.",
        H("Defect two forces a Pell equation"),
        Blocks(Describe.Lean(
            DescribeId.Create("roldan-four-piece-defect-two-necessity"),
            DeclarationHandle.Create(TheoremGid),
            H("The necessary direction of Roldán's defect-two classification"),
            StatementSource.FromAuthor(Disp(NecessityFormula())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/roldan2026taeuberarp")),
            Blocks(
                Paragraph(Text(
                    "Here p assigns each unit triangle in the side-n lattice hexagon to one of four nonempty "
                    + "pieces with convex closed realizations. The four pieces are pairwise noncongruent "
                    + "under Euclidean isometries. The defect Δ(p) is measured in unit triangles.")),
                Paragraph(Text(
                    "For n ≥ 3 the small-defect cap theorem produces an actual cap after symmetry. "
                    + "At its level k the cap has area (2n − k)² − n². Twice the deviation from the mean "
                    + "3n²/2 must be one of −3, −2, 2, 3. Deviation 2 gives the positive Pell equation.")),
                Paragraph(Text(
                    "The cap complement is partitioned by two lattice chords or by three rays meeting "
                    + "at a Y-junction. For n ≥ 1425 the area and congruence constraints on these forms "
                    + "give the Pell condition. For 3 ≤ n ≤ 1424, a square-root bound reduces the other "
                    + "cap deviations to eight candidate pairs, and exact cut tests settle these cases.")),
                Paragraph(Text(
                    "At n = 2 each area is between five and seven. Convex cell pieces are captured "
                    + "by slabs in the three axial coordinates. A finite exact-cover check on the "
                    + "24 elementary triangles excludes every balanced pairwise noncongruent cover."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-four-piece-defect-two"),
                ResolutionKind.Proved)))));

    private static Formula NecessityFormula()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var m = F.Id("m");
        var x = F.Id("x");
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var labels = Seq(Operatorname, Grp(F.Id("Fin")), Open, D(4), Close);
        var pieceType = Seq(Open, Operatorname, Grp(F.Id("Finset")), Open, Mathrm,
            Grp(F.Id("Cell")), Close, Close, Caret, Grp(labels));
        return Seq(
            Forall, Sp, n, Sp, InMacro, Sp, integers, Comma, Sp, p, Sp, InMacro, Sp, pieceType,
            Comma, Quad, Open, D(2), Sp, Le, Sp, n, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Partitions")), Open, n, Comma, Sp, p, Close, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Noncongruent")), Open, p, Close, Sp, Land, Sp,
            Delta, Open, p, Close, Sp, Eq, Sp, D(2), Close, Sp, Longrightarrow, Sp,
            Exists, Sp, m, Comma, Sp, x, Sp, InMacro, Sp, integers, Comma, Sp,
            D(0), Sp, Lt, Sp, m, Sp, Land, Sp, D(0), Sp, Lt, Sp, x, Sp, Land, Sp,
            n, Sp, Eq, Sp, D(2), m, Sp, Land, Sp,
            x, Caret, D(2), Sp, Minus, Sp, D(10), m, Caret, D(2), Sp, Eq, Sp, D(1));
    }
}
