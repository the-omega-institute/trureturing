using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.Roldan;

internal sealed class RoldanMainDocument : IScribeDocumentDefinition
{
    private const string MinimumGid =
        "D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/roldan2026taeuberarp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained minimum area defect of a three-piece triangular-lattice hexagon partition.",
        H("The exact three-piece defect of a lattice hexagon"),
        Blocks(Describe.Lean(
            DescribeId.Create("roldan-three-piece-defect-minimum"),
            DeclarationHandle.Create(MinimumGid),
            H("Roldán's Conjecture 6.3"),
            StatementSource.FromAuthor(Disp(MinimumFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "For each integer n ≥ 2, D₃(n) is the minimum of the largest piece area minus the smallest "
                    + "over partitions of the side-n regular triangular-lattice hexagon into exactly three nonempty, "
                    + "pairwise noncongruent convex polyiamonds. Each elementary triangle contributes one unit of area. "
                    + "The three pieces are disjoint on cells and may share boundary points. "
                    + "The axial coordinates recover Euclidean distances, so congruence includes all plane isometries, "
                    + "including reflections and isometries that do not preserve the lattice.")),
                Paragraph(Text(
                    "In the source formula, x₋ is the floor of n√3 and x₊ = x₋ + 1. "
                    + "II(x) minimizes the defect over second cuts in the T-partition family for a fixed chord of length x, "
                    + "ignoring congruence in that definition. I(x,y) is the spread of the full-chord area triple "
                    + "(x² − n², y² − n², 8n² − x² − y²). At n = 2 and n = 3, x₊ = 2n, "
                    + "so the source omits both II(x₊) and I(x₋,x₊). The minima there are 6 and 8, respectively.")),
                Paragraph(Text(
                    "The proof derives the two-chord or Y cut alternatives from an arbitrary admissible partition "
                    + "and compares its defect with the displayed value. Best second cuts give admissible T witnesses, "
                    + "and opposite parallel cuts give the full-chord witness for n ≥ 4. "
                    + "The Lean IsLeast conclusion gives both a partition attaining the displayed value and "
                    + "a lower bound for every admissible partition, in elementary-triangle units."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("roldan-2026-taeuber-arp-conjecture-63"), ResolutionKind.Proved)))));

    private static Formula MinimumFormula()
    {
        var n = F.Id("n");
        var defect = Call(new Formula.Subscript(F.Id("D"), D(3)), n);
        var lowerLength = new Formula.Subscript(F.Id("x"), Minus);
        var upperLength = new Formula.Subscript(F.Id("x"), Plus);
        var tLower = Call(Operator("II"), lowerLength);
        var tUpper = Call(Operator("II"), upperLength);
        var full = Call(Operator("I"), lowerLength, upperLength);

        return new Formula.Aligned([
            Seq(defect, Sp, Eq, Sp, tLower, Comma, Sp, n, Sp, Eq, Sp, D(2), Comma, Sp, D(3)),
            Seq(defect, Sp, Eq, Sp, Call(Operator("min"), tLower, tUpper, full),
                Comma, Sp, n, Sp, Ge, Sp, D(4))
        ]);
    }

    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(Formula head, params Formula[] args) => new Formula.Apply(head, [.. args]);
}
