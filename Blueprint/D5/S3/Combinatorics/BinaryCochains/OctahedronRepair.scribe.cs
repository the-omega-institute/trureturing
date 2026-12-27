using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinaryCochains;

internal sealed class OctahedronRepairDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/BinaryCochains/OctahedronRepair";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), f = F.Id("f"), g = F.Id("g"), p = F.Id("p"), q = F.Id("q"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula cross = C("crossing", x, y, z);
        Formula shifted = Plus(f, C("d0", g));
        Formula twoFaces = All(Vars(a, b, c), Same(Eq(C("d1", f, a, b, c), D(1)), C("oneOfTheTwoFaces", x, y, z, a, b, c)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "On the octahedron, an edge labelling with curl on two opposite faces needs at least three edges, and three halves of the defects always suffice.",
            H("Repairing curl on the octahedron"),
            Blocks(
                Paragraph(Text("The octahedron has three classes of two opposite vertices, and in each class the vertices are the two bits. Edges join vertices of different classes. The eight faces (a, b, c) take one vertex from each class, and the face opposite to (x, y, z) has the three opposite vertices. All labels are bits, added modulo two.")),
                Paragraph(Text("The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each face the sum of its three edge values. The weight of an edge labelling is the number of edges with value one, and defects is the number of faces with curl one.")),
                Paragraph(Text("For each face (x, y, z), crossing(x, y, z) is a fixed edge labelling with three edges. The predicate oneOfTheTwoFaces(x, y, z, a, b, c) says that (a, b, c) is the face (x, y, z) or the opposite face.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("crossing-edges-and-curl", "crossing_edges_and_curl", "The three edges of the crossing labelling",
                    All(Vars(x, y, z), And(C("edgesWithValueOne", cross, C("edge", C("opposite", x), C("opposite", y)), C("edge", C("opposite", x), z), C("edge", y, z)), All(Vars(a, b, c), Same(Eq(C("d1", cross, a, b, c), D(1)), C("oneOfTheTwoFaces", x, y, z, a, b, c))))),
                    "The value is one exactly on the edge from the opposite of x to the opposite of y, on the edge from the opposite of x to z, and on the edge from y to z. The curl is one exactly on the face (x, y, z) and on the opposite face.",
                    "This is Omega.BinaryCochain.crossing_support together with Omega.BinaryCochain.d1_crossing."),
                Law("opposite-defects-iff", "opposite_defects_iff", "Labellings with two opposite defects form one class",
                    All(Vars(x, y, z, f), Same(twoFaces, Some(g, Eq(shifted, cross)))),
                    "Equality of two edge labellings means equality on every edge.",
                    "This is Omega.BinaryCochain.antipodal_defects_iff."),
                Law("opposite-defects-minimum", "opposite_defects_minimum", "Two opposite defects cost three edges",
                    All(Vars(x, y, z, f), If(twoFaces, And(Some(g, And(Eq(shifted, cross), Eq(C("weight", shifted), D(3)))), All(g, Le(D(3), C("weight", shifted)))))),
                    "The minimum over all gradients is three, and it is reached at the crossing labelling.",
                    "This is Omega.BinaryCochain.antipodal_minimum."),
                Law("repair-ratio-iff", "repair_ratio_iff", "The best repair ratio on the octahedron",
                    All(Vars(p, q), Same(All(f, Some(g, Le(Times(q, C("weight", shifted)), Times(p, C("defects", f))))), Le(Times(D(3), q), Times(D(2), p)))),
                    "The numbers p and q are natural. For positive q the ratio p/q = 3/2 is therefore the least one for which every labelling has a gradient that leaves at most p/q edges per defect.",
                    "This is Omega.BinaryCochain.repair_ratio_iff."))));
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
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
