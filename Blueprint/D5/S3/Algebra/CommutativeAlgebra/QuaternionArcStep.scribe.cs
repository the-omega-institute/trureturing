using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class QuaternionArcStepDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s"), t = F.Id("t"), v = F.Id("v"), q = F.Id("q"), eta = F.Id("eta"), one = D(1), two = D(2);
        Formula arc = Paren(Less(Plus(one, Times(eta, v)), Over(Times(Pow(eta, two), Norm2(v)), two)));
        Formula half = Over(Times(eta, v), two), less = Paren(Less(one, half)), pure = Eq(C("re", v), D(0));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Modulo the cube of the increment, the second-order arc step of a quaternion along a pure direction has norm one exactly when its start has norm one, and it is the only solution of the Cayley equation with half the direction.",
            H("The second-order arc step of a quaternion"),
            Blocks(
                Paragraph(Text("Quaternions have coordinates in a commutative ring that contains one half, for example in the rational numbers. The increment η satisfies η³ = 0, and a jet quaternion has four coordinates of the form a₀ + a₁η + a₂η². All equations below are therefore equations modulo η³.")),
                Paragraph(Text("A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value.")),
                Paragraph(Text("A quaternion v is pure when its real part re(v) is zero. The arc step from s in the direction v is s times 1 + ηv − η²|v|²/2, where |v|² is the sum of the squares of the coordinates. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quaternion-arc-step-norm", "arc_step_norm_one_iff", "The arc step has norm one exactly for starts of norm one",
                    All("Quaternions", ["s", "v"], If(pure, Same(
                        Eq(Times(Paren(Times(s, arc)), Bar(Times(s, arc))), one), Eq(Norm2(s), one)))),
                    "The left equation is an equation of jet quaternions, so it contains the coefficients of η and η² as well.",
                    "This is Omega.Calculus.ArcMicrostep.arc_step_unit_iff."),
                Law("quaternion-arc-step-cayley", "arc_step_cayley_iff", "The arc step solves the Cayley equation",
                    All("Quaternions", ["v"], If(pure, And(
                        All("JetQuaternions", ["q"], Same(Eq(Times(q, less), Plus(one, half)), Eq(q, arc))),
                        Eq(Times(less, arc), Plus(one, half)),
                        Some("JetQuaternions", ["t"], And(Eq(Times(less, t), one), Eq(Times(t, less), one)))))),
                    "The factor 1 − ηv/2 has a two-sided inverse modulo η³, and the quotient of 1 + ηv/2 by it is the same on both sides.",
                    "The clauses are Omega.Calculus.ArcMicrostep.arc_unique, arc_cayley and line_inverse."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
    private static Formula Bar(Formula body) => Grp(Seq(Overline, Grp(body)));
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Some(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
