using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Potential15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lin2026takagi");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The order-15 triangular capacity inequalities rule out a profile of 24 colors.",
        H("The finite Takagi comparison"),
        Blocks(
            Node("weight", "Triangular weight", "The contribution of a color at coordinate y is max(b − |x − y|, 0), as an integer.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("comparison", "Integer comparison values", "The list is indexed from 0 through 15 and contains 0, 31, 47, 60, 64, 75, 75, 68, 68, 75, 75, 64, 60, 47, 31, 0. The n = 15 specialization of the comparison function in Lin’s §3 has these values after multiplication by 15. For x outside the list the definition returns zero.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("comparison_diff", "Second differences of the comparison", "The kernel checks each step satisfying b ≤ x and x + b ≤ 15. This range includes zero steps and every positive step used by the discrete minimum principle.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)),
            Node("noProfile24", "Incompatible endpoint bounds", "At each interior cut, either there is no color at that coordinate or there is a positive admissible cut width and the triangular capacity bound holds. A cut with no color supplies the comparison step b = 1. The minimum principle gives at least 31 at each endpoint 1 and 14 of the normalized integer potential, while their sum is 15 × (28 − 24) = 60.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock Node(string name, string title, string explanation, DescribeRole role,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("interval-order15-potential15-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title),
            Statement(name),
            provenance, Blocks(Paragraph(Text(explanation))), role);

    private static StatementSource Statement(string name) => name switch
    {
        "weight" => StatementSource.FromAuthor(Disp(All("x", N, All("b", N, All("y", N, Eqn(Call("weight", V("x"), V("b"), V("y")), Call("max", Sub(Call("Int", V("b")), Call("max", Sub(Call("Int", V("x")), Call("Int", V("y"))), Sub(Call("Int", V("y")), Call("Int", V("x"))))), D(0)))))))),
        "comparison_diff" => StatementSource.FromAuthor(Disp(All("x", N, All("b", N, Imp(And(Le(V("x"), D(1, 5)), And(Le(V("b"), V("x")), Le(Add(V("x"), V("b")), D(1, 5)))), Le(Sub(Sub(Mul(D(2), Call("comparison", V("x"))), Call("comparison", Sub(V("x"), V("b")))), Call("comparison", Add(V("x"), V("b")))), Mul(D(1, 5), Call("Int", V("b"))))))))),
        "noProfile24" => StatementSource.FromAuthor(Disp(NoProfile())),
        _ => StatementSource.WithoutFormula(),
    };

    private static Formula NoProfile()
    {
        var x = V("x");
        var b = V("b");
        var t = V("t");
        var colors = Call("Fin", D(2, 4));
        var coordinate = Call("coord", t);
        var bounded = All("t", colors, And(Le(D(1), coordinate), Le(coordinate, D(1, 4))));
        var empty = All("t", colors, Ne(coordinate, x));
        var admissible = And(Lt(D(0), b), And(Le(b, x), Le(Add(x, b), D(1, 5))));
        var capacity = Ex("b", N, And(admissible, Le(WeightSum(), Capacity())));
        var cuts = All("x", N, Imp(And(Lt(D(0), x), Lt(x, D(1, 5))), Or(empty, capacity)));
        return All("coord", Arr(colors, N), Imp(And(bounded, cuts), V("False")));
    }

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eqn(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => Rel(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Bin(Formula a, FormulaBinaryOperator op, Formula b) => new Formula.Binary(a, op, b);
    private static Formula Add(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Par(Formula a) => Seq(Open, a, Close);
    private static Formula Arr(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula N => Call("Nat");
    private static Formula WeightSum() =>
        Seq(new Formula.Subscript(Sum, Seq(V("t"), Colon, Call("Fin", D(2, 4)))), Sp,
            Par(Call("weight", V("x"), V("b"), Call("coord", V("t")))));
    private static Formula Capacity() =>
        Mul(Call("Int", V("b")), Par(Sub(Mul(D(2), Call("Int", V("b"))), D(1))));
}
