using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class MidpointChainRuleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule";

    public DocumentDefinition Create()
    {
        Formula f = F.Id("F"), i = F.Id("i"), m = F.Id("m"), s = F.Id("s"), x = F.Id("x"), midpoint = Eq(Plus(m, m), Plus(s, x));
        Formula xi = Sub("x", i), si = Sub("s", i), cube = Sub("cube", i);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over any commutative ring, the difference of a polynomial of degree at most two in any number of coordinates equals its derivative at the midpoint applied to the step, and for the cube of a coordinate four times the defect is the cube of the step.",
            H("The midpoint chain rule for polynomials of degree at most two"),
            Blocks(
                Paragraph(Text("A coordinate polynomial is an expression built from constants of a commutative ring and from coordinates by sums and products. The coordinates may be indexed by any type, and the degree is the one read off from the expression. The derivative of F at a point m applied to a vector h is formed by the sum rule and the product rule.")),
                Paragraph(Text("A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value.")),
                Paragraph(Text("The points m, s and x satisfy m + m = s + x in every coordinate, so m is a midpoint of the start s and the end x. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("midpoint-chain-rule", "midpoint_chain_rule", "The finite difference is the derivative at the midpoint",
                    All("Polynomials", ["F"], All("Points", ["m", "s", "x"], If(And(Le(C("degree", f), D(2)), midpoint),
                        Eq(Less(At(f, x), At(f, s)), C("derivative", f, m, Less(x, s)))))),
                    "Here derivative(F, m, h) is the derivative of F at m applied to h. The theorem needs no element one half in the ring.",
                    "This is Omega.Calculus.CoordinatePolynomial.midpoint_chain_rule."),
                Law("midpoint-cube-defect", "midpoint_cube_defect", "The defect for the cube of a coordinate",
                    All("Indices", ["i"], All("Points", ["m", "s", "x"], If(midpoint, Eq(
                        Times(D(4), Paren(Less(Paren(Less(At(cube, x), At(cube, s))), C("derivative", cube, m, Less(x, s))))),
                        Pow(Paren(Less(xi, si)), D(3)))))),
                    "The polynomial with index i is the cube of the coordinate with this index. No element one half is needed, and in a ring with one half the defect itself is a quarter of the cube of the step. The defect is not zero for a rational step different from zero, so the bound two on the degree cannot be raised.",
                    "This is Omega.Calculus.CoordinatePolynomial.four_mul_cube_defect."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula At(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
