using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ParityScoreRoundingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common rounding of an attained box optimum preserves all signed affine scores within a dimension-dependent loss.",
        H("Parity Rounding for Signed Scores"),
        Blocks(Describe.Lean(
            DescribeId.Create("signed-parity-approximation"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Polycubes/ParityScoreRounding.signed_parity_approximation"),
            H("Simultaneous rounding of an attained optimum"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let I be a finite coordinate set and J a finite nonempty set of rows. "
                    + "The integer endpoints l(i) and u(i) satisfy l(i) at most u(i) and differ by an even integer. "
                    + "Row j has a real offset c(j) and coefficients a(j,i) in the set consisting of minus one and one. "
                    + "Feasible(x,t) means that x lies in the real box and that t is at most every row score. "
                    + "Parity(z) means that every z(i) is an integer in its interval and congruent to l(i) modulo two.")),
                Paragraph(Text(
                    "The loss E is the minimum of the coordinate count and the row count minus one, "
                    + "except that the latter term is replaced by one when there are exactly three rows. "
                    + "There is a feasible optimizer (x,t) and one parity vector z such that every row at z has score at least t minus E.")),
                Paragraph(Text(
                    "Choose an extreme optimizer by restricting the hypograph to a compact upper slice. "
                    + "Perturbations supported in the strictly interior coordinates and the objective must inject into the row variations. "
                    + "A nonzero kernel direction would allow small perturbations of opposite signs in the same feasible set. "
                    + "The interior-coordinate count is therefore at most the row count minus one. "
                    + "Nearest parity rounding fixes every endpoint and costs at most one per interior coordinate. "
                    + "With three rows and two interior coordinates, the three projected signs miss at least one of the four sign pairs. "
                    + "If nearest rounding costs more than one, choose the neighboring corner that assigns the largest loss to the missing pair."))),
            DescribeRole.Theorem)),
        []));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Statement()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var y = F.Id("y");
        var s = F.Id("s");
        var z = F.Id("z");
        var j = F.Id("j");
        return Disp(new Formula.Aligned([
            Seq(Apply("BoxData", F.Id("I"), F.Id("J"), F.Id("l"), F.Id("u"), F.Id("a"), F.Id("c")),
                Sp, Rightarrow),
            Seq(Exists, Sp, x, Comma, Sp, t, Comma, Sp, Apply("Feasible", x, t)),
            Seq(Land, Sp, Open, Forall, Sp, y, Comma, Sp, s, Comma, Sp,
                Apply("Feasible", y, s), Sp, Rightarrow, Sp, s, Sp, Le, Sp, t, Close),
            Seq(Land, Sp, Open, Exists, Sp, z, Comma, Sp, Apply("Parity", z), Sp, Land, Sp,
                Open, Forall, Sp, j, Comma, Sp, t, Minus, F.Id("E"), Sp, Le, Sp,
                Apply("Score", j, z), Close, Close)
        ]));
    }
}
