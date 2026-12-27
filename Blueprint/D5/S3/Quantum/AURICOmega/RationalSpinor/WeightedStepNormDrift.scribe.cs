using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class WeightedStepNormDriftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/WeightedStepNormDrift";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), y = F.Id("y"), x = F.Id("x"), c = F.Id("c"), one = D(1);
        return DocumentDefinition.Create(ScribeNode.Create(
            "A weighted implicit quaternion step with a pure generator changes the squared norm by one minus twice the weight times the squared displacement.",
            H("Norm drift of a weighted implicit step"),
            Blocks(
                Paragraph(Text("Quaternions here have rational coordinates, written with an integer numerator and a common positive denominator. The generator a has real part zero. The weight is c = p/(d + 1) with an integer p and a natural number d, so it is an arbitrary rational number. The equation of the step is stated after clearing denominators, and rational numbers are compared by cross multiplication.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof. The theorem D5/S3/Quantum/AURICOmega/OmegaSphericalHaarMidpoint.alpha_sampling_norm_drift is the case of a start of norm one and the explicit step. It is a case of the theorem here because the explicit step satisfies the equation, which is Omega.Calculus.MidpointDrift.alpha_step_equation.")),
                Law("weighted-step-norm-drift", "weighted_step_norm_drift", "The drift is one minus twice the weight times the squared displacement",
                    All("Q", ["c"], All("RationalQuaternions", ["a", "y", "x"], If(And(Eq(C("re", a), D(0)),
                        Eq(Times(Paren(Plus(one, Times(c, a))), x), Times(Paren(Less(one, Times(Paren(Less(one, c)), a))), y))),
                        Eq(Less(Norm2(x), Norm2(y)), Times(Paren(Less(one, Times(D(2), c))), Norm2(Less(x, y))))))),
                    "The start is written y and the end x. The start may have any norm, including zero, and x is any solution of the equation.",
                    "This is Omega.Calculus.MidpointDrift.alpha_sampling_norm_drift_of_equation. The equation says that x - y is the negative of a times the weighted mean (1 - c) y + c x. Left multiplication by a quaternion of real part zero gives a vector orthogonal to the factor, so x - y is orthogonal to that mean, and expanding the squared norms gives the identity."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
