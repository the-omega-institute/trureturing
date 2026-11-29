using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class ScalarDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var a = F.Id("A");
        var b = F.Id("B");
        var v = Subtract(a, D(1));
        var p = Add(a, b);
        var q = Subtract(a, b);
        var lower = Add(Multiply(Power(b, D(2)),
            Add(Subtract(D(1), v), new Formula.Fraction(Power(v, D(2)), D(2)))),
            new Formula.Fraction(Power(b, D(4)), D(3, 2)));
        var distance = Power(Subtract(Call("sqrt", p), Call("sqrt", q)), D(2));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var statement = All("A", real, All("B", real,
            Implies(Le(D(0), p), Implies(Le(D(0), q), Implies(Le(a, D(2)), Le(lower, distance))))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Bound finite squared Hellinger distance using four weighted moments.",
            H("A pointwise fourth-order Hellinger estimate"),
            Blocks(Describe.Lean(DescribeId.Create("pointwise-fourth-order-hellinger"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar.pointwise_lower"),
                H("Square-root differences for two nonnegative masses"),
                StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If A is zero then B is zero. For positive A the squared difference is 2A times one minus the square root of 1 minus B squared over A squared. The square-root estimate follows by factoring its remainder as (1 minus s) cubed times (s plus 3) divided by 4, with s the square root. This remains valid when one of the two masses vanishes.")),
                    Paragraph(Text("With v equal to A minus 1, the reciprocal estimate follows by multiplying by 1 plus v and factoring the remainder as v squared times (1 minus v) divided by 2. The cap A at most 2 gives 4A cubed at most 32. For nonnegative weights, homogeneity of the square root permits summation. Substitution of the second, third and two fourth moments gives the polynomial bound, which dominates the linear bound on the closed unit interval."))),
                DescribeRole.Theorem))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula premise, Formula result) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, result);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
}
