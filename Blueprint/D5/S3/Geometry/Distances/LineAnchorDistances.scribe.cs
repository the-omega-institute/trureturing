using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances;

internal sealed class LineAnchorDistancesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Distances/LineAnchorDistances";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vc = F.Id("c");
        Formula vd = F.Id("d");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vq = F.Id("q");
        Formula vrepeated = F.Id("repeated");
        Formula vs = F.Id("s");
        Formula vsimple = F.Id("simple");
        Formula vt = F.Id("t");
        Formula vtree = F.Id("tree");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Squared distances to two different anchors determine positions on a line up to shift and reflection, while the edges of a tree do not show a repeated position.",
            H("Squared distances on a line, read on some pairs"),
            Blocks(
                Paragraph(Text("For integer positions s let dist(s, i, j) = (s(i) - s(j))^2, and let coord(s, p, q, i) = dist(s, p, i) + dist(s, p, q) - dist(s, q, i). A tree with the vertices 0, ..., n + 2 is given by the parent of every vertex except 0, and the parent comes earlier in the numbering.")),
                Paragraph(Text("simple has the coefficients 0, 1, 2, 3, -1 and repeated has 0, 1, 2, -3, 1 at the points 0 to 4. edge(i, j) says that i and j belong to the same one of the triangles 0, 1, 2 and 0, 3, 4. im(s, a, d) and re(s, a, d) are the imaginary and the real part of (a + ix)(a + iy)(a + iz) for the differences x, y, z of d s around the triangle 0, 3, 4.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("distances-from-two-anchors", "distances_from_two_anchors", "Two anchors at different positions give all squared distances",
                    All(Vars(vs, vp, vq), And(All(vi, Eq(C("coord", vs, vp, vq, vi), Times(D(2),
                        Times(Minus(C("s", vq), C("s", vp)), Minus(C("s", vi), C("s", vp)))))),
                        All(Vars(vi, vj), Eq(Times(D(4), Times(C("dist", vs, vp, vq), C("dist", vs, vi,
                        vj))), Pow(Minus(C("coord", vs, vp, vq, vi), C("coord", vs, vp, vq, vj)),
                        D(2)))))),
                    "If p and q have the same position, both sides of the second equation are zero.",
                    "These are Omega.TwoAnchors.coordinate_eq and distance_eq."),
                Law("positions-up-to-shift-and-reflection", "positions_up_to_shift_and_reflection", "The positions up to a shift and a reflection",
                    All(Vars(vs, vt, vp, vq), If(And(Ne(C("s", vp), C("s", vq)), All(vi,
                        And(Eq(C("dist", vs, vp, vi), C("dist", vt, vp, vi)), Eq(C("dist", vs, vq, vi),
                        C("dist", vt, vq, vi))))), Some(vc, Or(All(vi, Eq(C("t", vi), Plus(vc, C("s",
                        vi)))), All(vi, Eq(C("t", vi), Minus(vc, C("s", vi)))))))),
                    "The two anchors must have different positions.",
                    "This is Omega.TwoAnchors.shift_or_reflection."),
                Law("tree-distances-hide-repetition", "tree_distances_hide_repetition", "A tree does not show a repeated position",
                    All(Vars(vn, vtree), Some(Vars(vs, vt), And(C("injective", vs), Some(Vars(vi,
                        vj), And(Lt(vi, D(3)), Lt(vj, D(3)), Ne(vi, vj), Eq(C("t", vi), C("t", vj)))),
                        All(vi, If(And(Le(D(1), vi), Le(vi, Plus(vn, D(2)))), Eq(C("dist", vs, vi,
                        C("tree", vi)), C("dist", vt, vi, C("tree", vi)))))))),
                    "tree(i) is the parent of the vertex i. injective(s) says that s takes different values at different vertices.",
                    "This is Omega.TreeDistances.edges_do_not_detect_repetition."),
                Law("triangle-distances-hide-repetition", "triangle_distances_hide_repetition", "Two triangles do not show a repeated position",
                    And(All(Vars(vd, vi, vj), If(C("edge", vi, vj), Eq(C("dist", Times(vd,
                        vsimple), vi, vj), C("dist", Times(vd, vrepeated), vi, vj)))), C("injective",
                        vsimple), Eq(C("repeated", D(1)), C("repeated", D(4)))),
                    "injective(simple) says that the five coefficients at the points 0 to 4 are different, so the first placement has five different positions for d different from zero.",
                    "These are Omega.CubicAmbiguity.distances_agree and repeated_and_simple."),
                Law("triangle-orientation-of-third-order", "triangle_orientation_of_third_order", "The orientation separates only in third order",
                    All(Vars(va, vd), And(Eq(C("im", vsimple, va, vd), Neg(Times(D(1, 2), Pow(vd,
                        D(3))))), Eq(C("im", vrepeated, va, vd), Times(D(1, 2), Pow(vd, D(3)))),
                        Eq(C("re", vsimple, va, vd), C("re", vrepeated, va, vd)), If(And(Le(D(0), vd),
                        Le(Times(D(4), vd), va)), And(Le(Pow(va, D(6)), Times(Times(Plus(Pow(va, D(2)),
                        Times(D(9), Pow(vd, D(2)))), Plus(Pow(va, D(2)), Times(D(1, 6), Pow(vd,
                        D(2))))), Plus(Pow(va, D(2)), Pow(vd, D(2))))), Le(Times(D(1, 2, 8),
                        Times(Times(Plus(Pow(va, D(2)), Times(D(9), Pow(vd, D(2)))), Plus(Pow(va,
                        D(2)), Times(D(1, 6), Pow(vd, D(2))))), Plus(Pow(va, D(2)), Pow(vd, D(2))))),
                        Times(D(4, 2, 5), Pow(va, D(6)))))))),
                    "The two placements have opposite imaginary parts and equal real parts. The last clause bounds the product of the three squared moduli.",
                    "These are Omega.CubicAmbiguity.second_triangle and denominator_bounds."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
