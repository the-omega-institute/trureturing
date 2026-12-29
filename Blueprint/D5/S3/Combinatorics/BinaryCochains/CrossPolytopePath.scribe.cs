using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinaryCochains;

internal sealed class CrossPolytopePathDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/BinaryCochains/CrossPolytopePath";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), d = F.Id("d"), e = F.Id("e"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), t = F.Id("t");
        Formula path = C("path", x, y, z, t);
        return DocumentDefinition.Create(ScribeNode.Create(
            "In the four-dimensional cross-polytope, a labelling of four triangles has its defects on two opposite tetrahedra, and adding the curl of an edge labelling never leaves fewer than four triangles.",
            H("Opposite tetrahedra in the cross-polytope"),
            Blocks(
                Paragraph(Text("There are four classes of two opposite vertices, and in each class the vertices are the two bits. The complex has thirty-two triangles with vertices in three different classes and sixteen tetrahedra (a, b, c, d) with one vertex in each class. All labels are bits, added modulo two.")),
                Paragraph(Text("The curl d1 of an edge labelling has on each triangle the sum of its three edge values, and d2 of a triangle labelling has on each tetrahedron the sum of its four face values. The weight of a triangle labelling is the number of triangles with value one, and defects is the number of tetrahedra on which d2 is one.")),
                Paragraph(Text("The labelling path(x, y, z, t) marks the four triangles crossed on the way from the tetrahedron (x, y, z, t) to the opposite one when the vertices are exchanged one at a time in the order of the classes. The predicate oneOfTheTwo(x, y, z, t, a, b, c, d) says that (a, b, c, d) is one of these two tetrahedra.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("opposite-tetrahedra-need-four", "opposite_tetrahedra_need_four", "Two opposite tetrahedra cost four triangles",
                    All(Vars(x, y, z, t), And(Eq(C("weight", path), D(4)), Eq(C("defects", path), D(2)), All(Vars(a, b, c, d), Same(Eq(C("d2", path, a, b, c, d), D(1)), C("oneOfTheTwo", x, y, z, t, a, b, c, d))), All(e, Le(D(4), C("weight", Plus(path, C("d1", e))))))),
                    "The path labelling has weight four, and its d2 is one on exactly the two tetrahedra. Adding the curl of any edge labelling leaves at least four triangles.",
                    "This is Omega.BinaryCochain.monotone_path_sharp."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
