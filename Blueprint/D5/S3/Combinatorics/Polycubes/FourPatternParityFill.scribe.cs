using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourPatternParityFillDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourPatternParityFill";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact criterion for loss of three halves with four minimal feasible sets and four mixed patterns.",
        H("Parity Rounding on Four Mixed Patterns"),
        Blocks(Describe.Lean(
            DescribeId.Create("rectangle-four-patterns"),
            DeclarationHandle.Create(Module + ".rectangle_four_patterns"),
            H("Exact three-halves loss criterion for four occupied mixed patterns"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take natural left and right margins of a wall-free whole-block rectangle, a prescribed nearest distance D, "
                    + "a natural radius r, and any numbering of its k bilateral axes. The four generators of M are feasible and "
                    + "cover every feasible positive set from below. They are pairwise incomparable, hence are exactly the minimal "
                    + "feasible positive sets. Let beta be the number of occupied mixed patterns. In the expression, Vertex(x,t) "
                    + "means that the mixed sums x and score threshold t form an extreme point of the box with unanimous endpoints "
                    + "fixed and t bounded by every row. Optimal(t) requires t to dominate the score at every feasible point. P(r) is the original full-grid optimum. Sharp(M,r) means the four reduced rows can be numbered {0,1}, {0,2}, {0,3}, {1,2,3}, the radius r is odd, each group has at most r/2 axes, and the integer part of r/2 has parity opposite to the total number of axes in the mixed groups.")),
                Paragraph(Text(
                    "Exact(M,r) means r is zero or one, or r is even and two rows are never both positive on a mixed group. "
                    + "The four-row bound gives zero loss in these cases.")),
                Paragraph(Text(
                    "Discarding the unanimous groups preserves inclusion among the four rows. Sperner's theorem forces at least "
                    + "four mixed groups. There are six four-element antichains on four positions up to relabelling. The cycle "
                    + "cannot occur for one threshold because opposite winning edges and the losing diagonals have the same total weight. "
                    + "Only comparable columns can both have multiplicity greater than one. Exchanging one axis from each of incomparable "
                    + "patterns would require each exchanged weight to exceed the other. The infeasible empty set also forces D greater than k.")),
                Paragraph(Text(
                    "A partial substitution of a central axis forces opposite strict weight inequalities if a star or an opposite triangle center repeats. Both centers therefore have one axis. Outside Sharp(M,r), the five shapes have a common legal grid vector losing at most one. Singletons and their complements use endpoints and nearest neighbors. The triangle case balances the single axis against the leaf bounds, and the triangle with a pendant edge uses a balanced split. In the star use the half-radius target when the leaves can reach it, or the large leaf lower endpoint otherwise. Exact compression restores the common unanimous offset and lifts the vector to the full grid.")),
                Paragraph(Text(
                    "StarValues(M,r,t) imposes the following equalities in every numbering with the star shape. "
                    + "Subtract the unanimous offset from t and P(r). Write e for r modulo two, L for e times the "
                    + "largest leaf size, and m for the integer part of r/2. The real value is the smaller of r/2 "
                    + "and r minus L. The grid value is r minus L if 2L exceeds r, and otherwise m minus the residue "
                    + "of m minus L minus 3e modulo two. The four-row sum is twice the center, and the two pairs "
                    + "omitting the largest leaf bound the value by the center minus that leaf. The real witness gives a feasible "
                    + "point of the mixed-coordinate polyhedron. The parity witness lifts to the original grid.")),
                Paragraph(Text(
                    "Singletons(M) means that the reduced rows are the four singletons. In this shape the lower "
                    + "endpoints attain the real optimum. For even r the gap is m modulo two on a star and zero in "
                    + "the other shapes. At even radius a separating pair gives a common upper bound reached by the zero mixed vector. "
                    + "At even radius, for the complements of singletons, two singleton columns bound the real value above the offset "
                    + "by twice the radius, and all four mixed coordinates equal to r attain it.")),
                Paragraph(Text(
                    "TriangleValues(M,r,t) applies to a singleton opposite a triangle at odd r. "
                    + "With L the largest leaf multiplicity, P(r) above the offset is minus L minus one. "
                    + "At r equal to one all coordinates are fixed and the singleton attains that value for both scores. For odd r at least three, the singleton and the opposite edge average to at most minus "
                    + "the largest leaf. The center two and the leaves at their lower endpoints attain the "
                    + "real bound. Grid parity excludes that value, and the center one realizes the next score.")),
                Paragraph(Text(
                    "With left margins all one, right margins (3,2,2,2), distance seven and radius three, the minimal sets are "
                    + "{0,1}, {0,2}, {0,3} and {1,2,3}. The mean of their scores is half the first coordinate. The point with that "
                    + "coordinate three and all other coordinates three halves attains three halves. Every original-grid score is even, "
                    + "and all ones attain zero, giving equality in the bound. At radius two the same rectangle has real optimum one and grid optimum zero, attaining the one-unit bound.")),
                Paragraph(Text(
                    "At radius five the four-axis star has real score five halves and grid score two. "
                    + "With left margins all one, right margins (7,3,3,4,4) and distance fourteen, the minimal "
                    + "sets are {0,1,2}, {0,3}, {0,4} and {1,2,3,4}. Axes one and two occupy one leaf group. "
                    + "At radius five the real score is again five halves. The total mixed multiplicity "
                    + "is now five. Its parity differs from the integer part of half the radius, giving "
                    + "grid score one and loss three halves."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowParityFill")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourPatternIncidence")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourPatternStar"))]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var r = F.Id("r");
        var p = Apply("P", r);
        var beta = F.Id("b");
        return Disp(new Formula.Aligned([
            Seq(Apply("MinimalCover", F.Id("L"), F.Id("R"), F.Id("D"), F.Id("M")),
                Sp, Land, Sp, Apply("Card", F.Id("M")), Eq, Num(4), Sp, Land, Sp,
                beta, Le, Num(4), Sp, Rightarrow),
            Seq(beta, Eq, Num(4), Sp, Land, Sp, F.Id("k"), Lt, F.Id("D"), Sp, Land, Sp,
                Apply("Reachable", F.Id("L"), F.Id("R"), F.Id("D"))),
            Seq(Land, Sp, Exists, Sp, x, Comma, Sp, t, Comma, Sp, Apply("Vertex", x, t),
                Sp, Land, Sp, Apply("Optimal", t), Sp, Land, Sp, p, Sp, Le, Sp, t, Sp, Le,
                Sp, p, Plus, new Formula.Fraction(Num(3), Num(2))),
            Seq(Land, Sp, Open, t, Eq, p, Plus, new Formula.Fraction(Num(3), Num(2)), Sp,
                Leftrightarrow, Sp, Apply("Sharp", F.Id("M"), r), Close),
            Seq(Land, Sp, Open, Neg, Sp, Apply("Sharp", F.Id("M"), r), Sp,
                Rightarrow, Sp, t, Le, Sp, p, Plus, Num(1), Close),
            Seq(Land, Sp, Open, Apply("Exact", F.Id("M"), r), Sp,
                Rightarrow, Sp, t, Eq, p, Close),
            Seq(Land, Sp, Apply("StarValues", F.Id("M"), r, t), Sp, Land, Sp, Open,
                Apply("Singletons", F.Id("M")), Sp, Rightarrow, Sp, t, Eq, p, Close),
            Seq(Land, Sp, Open, Apply("Even", r), Sp, Rightarrow, Sp,
                t, Minus, p, Eq, Apply("EvenGap", F.Id("M"), r), Close),
            Seq(Land, Sp, Apply("TriangleValues", F.Id("M"), r, t))
        ]));
    }
}
