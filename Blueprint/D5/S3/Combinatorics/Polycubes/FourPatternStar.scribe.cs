using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourPatternStarDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourPatternStar";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact scores of a four-group star with a singleton center.",
        H("Real and Grid Scores of a Star"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-group-star-scores"),
            DeclarationHandle.Create(Module + ".star_formula"),
            H("The star at every natural radius"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The positive groups in the four rows are {0,1}, {0,2}, {0,3}, {1,2,3}. "
                    + "The center has one axis and the three leaf multiplicities are positive. "
                    + "Repeated incidence columns must be comparable, so at most one leaf can repeat. "
                    + "Let e be r modulo two, n the largest leaf multiplicity, L = ne, and m the integer part of r/2. "
                    + "Each group of size s has interval from se to sr and its legal grid has step two.")),
                Paragraph(Text(
                    "The real value u is the smaller of r/2 and r minus L. If 2L exceeds r, the grid value g is r minus L. "
                    + "Otherwise g is m minus the residue of m minus L minus 3e modulo two. "
                    + "Scores means the two optima are attained and every feasible point has minimum row score at most "
                    + "the corresponding value. The sharp case requires odd r, every group of size at most r/2, "
                    + "and m of parity opposite to the sum of the four multiplicities. "
                    + "EvenGap(r) is m modulo two.")),
                Paragraph(Text(
                    "The sum of the four rows is twice the central coordinate. Averaging the two pairs that omit "
                    + "the largest leaf bounds the optimum by the center minus that leaf. If 2L is at most r, "
                    + "the real witness has center r and three leaves r/2. The integer witness takes the largest "
                    + "leaf at r minus g and the other leaves at the smallest values of parity e at least g. "
                    + "Grid row parity and the sum bound give the matching upper bound. If 2L exceeds r, "
                    + "the largest leaf stays at L and the other leaves can be chosen between r minus L and L. "
                    + "At radii zero and one all group intervals collapse."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourPatternIncidence"))]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement()
    {
        var r = F.Id("r");
        var n = F.Id("n");
        var u = F.Id("u");
        var g = F.Id("g");
        var sharp = Apply("Sharp", r, n);
        return Disp(new Formula.Aligned([
            Seq(Apply("Star", n), Sp, Rightarrow, Sp, Apply("Scores", r, n, u, g)),
            Seq(Land, Sp, Open, u, Minus, g, Eq, new Formula.Fraction(Num(3), Num(2)),
                Sp, Leftrightarrow, Sp, sharp, Close),
            Seq(Land, Sp, Open, Neg, Sp, sharp, Sp, Rightarrow, Sp, u, Le, Sp, g, Plus, Num(1), Close),
            Seq(Land, Sp, Open, Apply("Even", r), Sp, Rightarrow, Sp,
                u, Minus, g, Eq, Apply("EvenGap", r), Close)
        ]));
    }
}
