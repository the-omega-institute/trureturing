using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinaryCochains;

internal sealed class OctahedronAnnulusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus";

    public DocumentDefinition Create()
    {
        Formula e = F.Id("e"), f = F.Id("f"), g = F.Id("g"), h = F.Id("h"), k = F.Id("k"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula closed = C("closed", f);
        Formula shifted = Plus(f, C("d0", g));
        return DocumentDefinition.Create(ScribeNode.Create(
            "On the octahedron without two opposite faces, the sum around one great circle decides whether a labelling is a gradient, and no contraction exists.",
            H("Binary labellings on an annulus"),
            Blocks(
                Paragraph(Text("The octahedron has three classes of two opposite vertices, and in each class the vertices are the two bits. Edges join vertices of different classes. The eight faces (a, b, c) take one vertex from each class, and the face opposite to (x, y, z) has the three opposite vertices. All labels are bits, added modulo two.")),
                Paragraph(Text("The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each face the sum of its three edge values. The weight of an edge labelling is the number of edges with value one.")),
                Paragraph(Text("The annulus keeps all vertices and edges and removes the faces (x, y, z) and its opposite. The predicate closed(f) says that the curl of f is zero on the six faces that remain. The great circle consists of the four edges between the first two classes, and circle(f) is the sum of f over them. The labelling crossing(x, y, z) has value one on three edges, one of each great circle.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("gradient-iff-even-circle", "gradient_iff_even_circle", "Gradients on the annulus",
                    All(Vars(x, y, z, f), Same(Some(g, Eq(f, C("d0", g))), And(closed, Eq(C("circle", f), D(0))))),
                    "Four edge values decide the question once the six faces are known to be closed.",
                    "This is Omega.BinaryCochain.gradient_iff_closedOff_even."),
                Law("crossing-class-iff-odd-circle", "crossing_class_iff_odd_circle", "The only other class",
                    All(Vars(x, y, z, f), Same(Some(g, Eq(shifted, C("crossing", x, y, z))), And(closed, Eq(C("circle", f), D(1))))),
                    "Up to gradients there are two closed labellings: zero and the crossing labelling.",
                    "This is Omega.BinaryCochain.crossing_iff_closedOff_odd."),
                Law("odd-circle-needs-three-edges", "odd_circle_needs_three_edges", "An odd circle costs three edges",
                    All(Vars(x, y, z, f), If(And(closed, Eq(C("circle", f), D(1))), All(g, Le(D(3), C("weight", shifted))))),
                    "The weight counts all twelve edges. No gradient brings it below three.",
                    "This is Omega.BinaryCochain.three_le_of_odd_circle."),
                Law("no-contraction", "no_contraction", "The annulus has no contraction",
                    Not(Some(Vars(h, k), All(e, Eq(Plus(C("d0", C("h", e)), C("k", C("d1", e))), e)))),
                    "Here h sends edge labellings to vertex labellings, and k sends labellings of the six kept faces to edge labellings. The removed faces are those with all three bits zero and with all three bits one. The maps are arbitrary. They need not respect addition, and k need not send zero to zero. Here d1(e) is restricted to the six kept faces.",
                    "This is Omega.BinaryCochain.band_no_contraction."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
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
