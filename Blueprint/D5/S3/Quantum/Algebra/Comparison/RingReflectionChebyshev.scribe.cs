using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Comparison;

internal sealed class RingReflectionChebyshevDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/Comparison/RingReflectionChebyshev";

    public DocumentDefinition Create()
    {
        Formula n = F.Id("n"), zero = D(0), one = D(1), next = Plus(n, one), x0 = Sub("x", zero), x1 = Sub("x", one), xn = Sub("x", n), xs = Sub("x", next);
        Formula c = Paren(C("dot", x0, x1));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over any commutative ring, the ternary reflection recurrence of quaternions from two terms of norm one is equivalent to unit norms with the Chebyshev closed form and Chebyshev inner products.",
            H("The ternary reflection recurrence over a commutative ring"),
            Blocks(
                Paragraph(Text("A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. The ring need not be ordered, and two need not be invertible in it.")),
                Paragraph(Text("The quaternions have four coordinates in the ring, |x|² is the sum of the squares of the coordinates and a·b is the dot product. The polynomials T(n) and U(n) are the Chebyshev polynomials of the first and of the second kind, with U(−1) = 0.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("ring-reflection-chebyshev", "reflection_iff_chebyshev", "The recurrence is equivalent to the closed form",
                    All("QuaternionSequences", ["x"], Same(
                        And(Eq(Norm2(x0), one), Eq(Norm2(x1), one),
                            All("N", ["n"], Eq(Sub("x", Plus(n, D(2))), Times(xs, Bar(xn), xs)))),
                        All("N", ["n"], And(Eq(Norm2(xn), one),
                            Eq(xs, Less(Times(At(Sub("U", n), c), x1), Times(At(Sub("U", Less(n, one)), c), x0))),
                            Eq(C("dot", x0, xn), At(Sub("T", n), c)))))),
                    "Both sides speak about the same sequence, and the argument of the polynomials is the dot product of its first two terms.",
                    "This is Omega.Chebyshev.reflection_iff_chebyshev."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula At(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
    private static Formula Bar(Formula body) => Grp(Seq(Overline, Grp(body)));
    private static Formula Sub(string name, Formula index) => new Formula.Subscript(F.Id(name), index);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
