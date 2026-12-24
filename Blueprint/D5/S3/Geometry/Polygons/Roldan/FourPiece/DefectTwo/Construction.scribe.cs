using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo;

internal sealed class RoldanFourPiecePellClassificationDocument : IScribeDocumentDefinition
{
    private const string TheoremGid =
        "D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.exists_partition_defect_two_iff_pell";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive Pell sides are exactly the sides admitting a four-piece partition of defect two.",
        H("The four-piece defect-two classification"),
        Blocks(Describe.Lean(
            DescribeId.Create("roldan-four-piece-defect-two-classification"),
            DeclarationHandle.Create(TheoremGid),
            H("Classification by the positive Pell equation"),
            StatementSource.FromAuthor(Disp(ClassificationFormula())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/roldan2026taeuberarp")),
            Blocks(
                Paragraph(Text(
                    "For an integer side n ≥ 2, an admissible partition p assigns each unit triangle "
                    + "to one of four nonempty pieces with convex closed realizations. Pairwise "
                    + "noncongruence is with respect to Euclidean isometries. The defect Δ(p) "
                    + "is the largest minus the smallest area in elementary triangles.")),
                Paragraph(Text(
                    "The necessary condition follows from the cap, complement and side-two analyses. "
                    + "For sufficiency, let n = 2m for a positive Pell solution (m,x). The square "
                    + "residues modulo eight give 4 ∣ n, and the equation gives n < x < 2n. "
                    + "Set k = 2n − x and q = n/4.")),
                Paragraph(Text(
                    "In the hexagon with axial coordinates u,v, cut at u = −k and u = 0, "
                    + "and split the half u ≥ 0 at v = −q. These integer cuts partition the cells, "
                    + "and the four boxes have nonempty interiors and convex realizations. "
                    + "The cap, strip, parallelogram and fourth region have areas 3n²/2 + 1, "
                    + "3n²/2 − 1, 3n²/2 and 3n²/2 respectively.")),
                Paragraph(Text(
                    "Their squared diameters in the same order are x², 4n², 37n²/16 and 25n²/16. "
                    + "For the cap, strip and fourth region, the square of the largest axial width "
                    + "bounds the squared distance, and an axial edge attains the maximum. The parallelogram "
                    + "attains its maximum on the diagonal with same-sign axial displacements. "
                    + "The Pell equation makes the four squared diameters distinct."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-four-piece-defect-two"),
                ResolutionKind.Proved)))));

    private static Formula ClassificationFormula()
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
            Forall, Sp, n, Sp, InMacro, Sp, integers, Comma, Sp,
            D(2), Sp, Le, Sp, n, Sp, Longrightarrow, Sp, Open,
            Open, Exists, Sp, p, Sp, InMacro, Sp, pieceType, Comma, Sp,
            Operatorname, Grp(F.Id("Partitions")), Open, n, Comma, Sp, p, Close, Sp, Land, Sp,
            Operatorname, Grp(F.Id("Noncongruent")), Open, p, Close, Sp, Land, Sp,
            Delta, Open, p, Close, Sp, Eq, Sp, D(2), Close, Sp, Leftrightarrow, Sp,
            Open, Exists, Sp, m, Comma, Sp, x, Sp, InMacro, Sp, integers, Comma, Sp,
            D(0), Sp, Lt, Sp, m, Sp, Land, Sp, D(0), Sp, Lt, Sp, x, Sp, Land, Sp,
            n, Sp, Eq, Sp, D(2), m, Sp, Land, Sp,
            x, Caret, D(2), Sp, Minus, Sp, D(1, 0), m, Caret, D(2), Sp, Eq, Sp, D(1), Close, Close);
    }
}
