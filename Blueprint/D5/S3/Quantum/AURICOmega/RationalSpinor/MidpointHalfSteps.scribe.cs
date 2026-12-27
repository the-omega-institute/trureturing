using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class MidpointHalfStepsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), c = F.Id("c"), s = F.Id("s"), x = F.Id("x"), y = F.Id("y"), zero = D(0), one = D(1), two = D(2);
        Formula rest = Paren(Less(one, c)), end = Times(x, Bar(y), x), pure = Eq(C("re", s), zero);
        Formula step = Eq(Times(Paren(Less(one, s)), x), Times(Paren(Plus(one, s)), y));
        Formula squared = Pow(Paren(Over(Less(one, Norm2(s)), Plus(one, Norm2(s)))), two), single = Over(one, Plus(one, Norm2(s)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The squared-norm ratio of a weighted implicit quaternion step with a pure generator, and the projective and signed fidelities of both halves of a midpoint step.",
            H("Norm ratio and fidelities of implicit quaternion steps"),
            Blocks(
                Paragraph(Text("Quaternions have rational coordinates, and |x|² is the sum of their squares. The real part is written re(x). The start of a step is written y and its end x.")),
                Paragraph(Text("The projective fidelity of two nonzero quaternions is projective(a, b) = (a·b)²/(|a|² |b|²), and the signed fidelity of two unit quaternions is signed(a, b) = (1 + a·b)/2. The midpoint equation (1 − s) x = (1 + s) y describes the first half of a step from y to x conj(y) x, and the second half leads from x to x conj(y) x.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("weighted-step-norm-ratio", "weighted_step_norm_ratio", "The ratio of the squared norms",
                    All("Q", ["c"], All("RationalQuaternions", ["a", "y", "x"], If(And(Eq(C("re", a), zero),
                        Eq(Times(Paren(Plus(one, Times(c, a))), x), Times(Paren(Less(one, Times(rest, a))), y))),
                        Eq(Norm2(x), Times(Over(Plus(one, Times(Pow(rest, two), Norm2(a))), Plus(one, Times(Pow(c, two), Norm2(a)))), Norm2(y)))))),
                    "The start y may have any norm. The weight one half gives the ratio one.",
                    "This is Omega.Calculus.MidpointDrift.step_normSq_ratio."),
                Law("midpoint-projective-half-steps", "midpoint_projective_half_steps", "The projective fidelities of both halves",
                    All("RationalQuaternions", ["s", "y", "x"], If(And(pure, Ne(y, zero), step), And(
                        Eq(C("projective", y, x), squared), Eq(C("projective", x, end), squared)))),
                    "The start y has to be different from zero and need not have norm one.",
                    "This is Omega.Calculus.MidpointDrift.midpoint_projective_kernel."),
                Law("midpoint-signed-half-steps", "midpoint_signed_half_steps", "The signed fidelities of both halves",
                    All("RationalQuaternions", ["s", "y", "x"], If(And(pure, Eq(Norm2(y), one), step), And(
                        Eq(C("signed", y, x), single), Eq(C("signed", x, end), single)))),
                    "This is Omega.Calculus.MidpointDrift.midpoint_signed_kernel."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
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
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
