using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourRowParityFillDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourRowParityFill.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Up to four covering rows admit a common parity rounding with loss at most two, attained by a rectangular threshold.",
        H("Parity Rounding for Four Rows"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-row-parity-approximation"),
                DeclarationHandle.Create(Module + "four_row_parity_approximation"),
                H("Common parity rounding of affine rows"),
                StatementSource.FromAuthor(Rounding()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "Let I be a finite coordinate set and J a nonempty finite row set. Each row has a real offset "
                        + "and coefficients of absolute value at most one on the nondegenerate intervals when there is more than one row. With three or four rows each such coefficient is minus one or one. "
                        + "With one row all coefficients may be arbitrary. A fixed coordinate "
                        + "contributes to the row offset. The integer endpoints of each interval "
                        + "are ordered and have matching parity. Box(x,t) requires x in the real box and t at most every row score. "
                        + "Parity(z) requires each z coordinate to be an integer in its interval and congruent to its lower endpoint. "
                        + "The common loss allowance E is the minimum of the number of intervals with distinct endpoints "
                        + "and the row-count bound. The latter is zero for one row, one for two or three rows, two for four rows, and the row count minus one for five or more rows. "
                        + "Vertex(x,t) means (x,t) is an extreme point of Box. Optimal(t) means t is at least every feasible objective. "
                        + "ExactIfSingle(x,z) requires z to agree with x in every coordinate in the one-row case.")),
                    Paragraph(Text(
                        "The number of interior coordinates at an extreme optimum is at most the row count minus one. For two and for five or more rows, nearest legal rounding gives unit loss per interior coordinate. With four rows at most three coordinates are interior. "
                        + "For one row every coordinate is an endpoint, so the optimum itself supplies the parity vector. "
                        + "Nearest rounding is enough when the sum of its errors is at most two. Otherwise three errors are positive "
                        + "and each coordinate has two legal neighbors. Reorient the signs toward the closest neighbor. "
                        + "For the closest corner and its three single-coordinate flips, only one sign triple per corner can lose "
                        + "more than two. If any such sign triple is absent, choose its corner. If all four occur, flipping two "
                        + "coordinates keeps the loss at most two on all four rows."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-group-rounding"),
                DeclarationHandle.Create(Module + "four_group_rounding"),
                H("Two-unit bound on the original rectangular grid"),
                StatementSource.FromAuthor(Rectangle()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a wall-free rectangle with whole source blocks, prescribed nearest distance D "
                        + "and natural radius r and any numbering of the bilateral axes. "
                        + "Cover(M,F) means that M consists of feasible positive sets and every feasible positive set contains "
                        + "a set of M. The family M has at least one member and at most four. Group axes by their memberships in M. "
                        + "Fix the unanimous groups at their favorable endpoints and let the other b occupied sums vary "
                        + "over their real intervals. Box(x,t) requires these intervals and t at most every row score. "
                        + "Vertex(x,t) means (x,t) is an extreme point of Box. Optimal(t) means t is at least every feasible objective. "
                        + "The loss allowance E is zero at radii zero and one, at even radii if two cover members are never both positive on a mixed group, and when a member of M "
                        + "has no positive mixed coordinate. The last condition includes zero or one occupied mixed group. Otherwise "
                        + "E is the smaller of b and the row-count bound, with the four-row bound reduced to one when two distinct "
                        + "members are comparable by inclusion.")),
                    Paragraph(Text(
                        "Reachable(L,R,D) means the original feasible sign family is nonempty. "
                        + "Any member of the cover gives an aligned feasible sign that transports to an original sign. If D is below the number of bilateral axes, every orientation is feasible at both distances. The two sign families therefore agree, and the score calculation uses the same box and grid. "
                        + "The attained box optimum is at least the original full-grid score P(r). Apply the four-row estimate "
                        + "on the mixed groups, and extend the common vector by the unanimous endpoints. "
                        + "Exact score compression lifts the resulting vector to the original grid. If one row is negative "
                        + "on every mixed group, it has the smallest score throughout the box. The common lower endpoints "
                        + "maximize it and lift exactly to the original grid. If two rows are never both positive on a mixed group, their mean "
                        + "score is at most the common offset. At even radius the zero mixed vector attains it on all rows. If one cover member contains another, its row "
                        + "inequality is redundant by nonnegativity and the common offset. Removing that inequality preserves the "
                        + "entire real box and its extreme points. Use the smaller-row estimate on the original groups.")),
                    Paragraph(Text(
                        "Take left margins all one, right margins (2,3,4,4,6), nearest distance thirteen and radius three. "
                        + "The gaps (1,2,3,3,5) and positive demand eight give four minimal sets "
                        + "{1,2,3}, {0,1,4}, {2,4} and {3,4} with zero-based axis numbers. "
                        + "Every axis has a distinct mixed pattern. For aligned coordinates (a,b,c,d,e), the four scores are "
                        + "minus a plus b plus c plus d minus e, a plus b minus c minus d plus e, "
                        + "minus a minus b plus c minus d plus e, and minus a minus b minus c plus d plus e.")),
                    Paragraph(Text(
                        "Averaging the four scores bounds their minimum by (e-a)/2, at most one. "
                        + "The real vector (1,1,2,2,3) attains one. Equality forces e to be three and a and b to be one, "
                        + "then forces c and d to be two. The parity grid requires all five coordinates to be odd. "
                        + "Hence its odd optimum is at most minus one. The all-ones aligned vector attains minus one. "
                        + "The loss of two is thus attained."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Rounding()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var z = F.Id("z");
        var j = F.Id("j");
        return Disp(new Formula.Aligned([
            Seq(Apply("AffineBox", F.Id("I"), F.Id("J"), F.Id("l"), F.Id("u"), F.Id("a"), F.Id("c")),
                Sp, Rightarrow),
            Seq(Exists, Sp, x, Comma, Sp, t, Comma, Sp, Apply("Vertex", x, t), Sp, Land, Sp,
                Apply("Optimal", t)),
            Seq(Land, Sp, Open, Exists, Sp, z, Comma, Sp, Apply("Parity", z), Sp, Land, Sp,
                Apply("ExactIfSingle", x, z), Sp, Land, Sp,
                Open, Forall, Sp, j, Comma, Sp, t, Minus, F.Id("E"), Sp, Le, Sp,
                Apply("Score", j, z), Close, Close)
        ]));
    }

    private static Formula Rectangle()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var p = Apply("P", F.Id("r"));
        return Disp(new Formula.Aligned([
            Seq(Apply("Rectangle", F.Id("L"), F.Id("R"), F.Id("D"), F.Id("r"), F.Id("e")),
                Sp, Land, Sp, Apply("Cover", F.Id("M"), F.Id("F")), Sp, Land, Sp,
                Num(1), Le, Apply("Card", F.Id("M")), Le, Num(4), Sp, Rightarrow),
            Seq(Apply("Reachable", F.Id("L"), F.Id("R"), F.Id("D")), Sp, Land, Sp, Exists, Sp, x, Comma, Sp,
                t, Comma, Sp, Apply("Vertex", x, t), Sp, Land, Sp, Apply("Optimal", t)),
            Seq(Land, Sp, p, Sp, Le, Sp, t, Sp, Le, Sp, p, Plus, F.Id("E"))
        ]));
    }
}
