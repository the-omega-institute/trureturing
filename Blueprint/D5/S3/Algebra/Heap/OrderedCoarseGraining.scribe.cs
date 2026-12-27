using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.Heap;

internal sealed class OrderedCoarseGrainingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/Heap/OrderedCoarseGraining";

    public DocumentDefinition Create()
    {
        Formula g = F.Id("G"), p = F.Id("P"), b = F.Id("B"), c = F.Id("C"), d = F.Id("D"), s = F.Id("s"), t = F.Id("t"), u = F.Id("U"), w = F.Id("w");
        Formula laws = C("GroupLaws", g);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Replacing a factor inside an ordered product multiplies it on the right by a conjugate, so the change of a path under gluing steps is an ordered product of cells carried back to its first point.",
            H("Ordered products around cells"),
            Blocks(
                Paragraph(Text("The factors lie in a group that need not be commutative. A product of several factors is taken from left to right, and an inverse is written inv. Equality in the statements is a relation that the group laws make a congruence.")),
                Paragraph(Text("U assigns a group element to each ordered pair of points. A path is a finite list of points, and holonomy(s) is the product of the values of U along the consecutive pairs of the path s, with later pairs on the left. The path with one point has the value one.")),
                Paragraph(Text("A gluing step writes the current path as three consecutive parts and replaces the middle part by another path with the same two ends. Its anchored cell is inv(P) inv(B) C P, where P is the value of the unchanged first part, B that of the replaced part and C that of its replacement.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("replace-middle-factor", "replace_middle_factor", "Replacing the middle factor of a product",
                    If(laws, All(Vars(p, b, c, d), Eq(C("prod", d, c, p), C("mul", C("prod", d, b, p), C("prod", C("inv", p), C("inv", b), c, p))))),
                    "The change from B to C appears as the cell inv(B) C, conjugated by the factor P on its right.",
                    "This is Omega.GroupOps.Laws.coarse_grain."),
                Law("holonomy-after-gluing", "holonomy_after_gluing", "The path after a list of gluing steps",
                    If(And(laws, C("gluing", s, t, w)), Eq(C("holonomy", t), C("mul", C("holonomy", s), C("anchoredCells", w)))),
                    "Here w is a list of gluing steps that leads from the path s to the path t, and anchoredCells(w) is the ordered product of their anchored cells. The list is given. That a triangulated surface has such a list is not part of the statement.",
                    "This is Omega.SimplicialCoboundary.Gluings.holonomy_eq."),
                Law("anchored-cell-eq-loop", "anchored_cell_eq_loop", "An anchored cell is a closed path",
                    If(And(laws, C("reversible", u)), Eq(C("anchoredCell", w), C("holonomy", C("lasso", w)))),
                    "Reversible means U(b, a) = inv(U(a, b)) for all points. The lasso of a step runs from the first point along the unchanged first part, along the replacement, back along the replaced part and back to the first point.",
                    "This is Omega.SimplicialCoboundary.Gluings.anchoredCell_eq_holonomy."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
