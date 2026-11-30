using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit;

internal sealed class RHMangoldtRampTentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted midpoint excess has an exact local response for each ramp.",
        H("Exact midpoint response of a normalized ramp"),
        Blocks(Describe.Lean(
            DescribeId.Create("ramp-midpoint-excess"),
            DeclarationHandle.Create(Prefix + "ramp_midpoint_excess_eq_max_min"),
            H("Exact weighted midpoint excess"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The right-hand side is the source readout rampTent(p,q,y,x). "
                    + "Split at x = y, and on the upper side also split at qx = py. "
                    + "The signs select the appropriate branches of the two maxima and the minimum.")),
                Paragraph(Text("For p = 2, q = 1 and y = 1, the value is zero at x = 1/2 "
                    + "and x = 2 and is one at x = 1.")),
                Paragraph(Text("For a positive integer n, the normalized ramp in "
                    + "MangoldtCriticalGap, using the weight from CompleteMangoldtLaplace, "
                    + "has the form Λ(n) max(exp(t/2)/n − exp(−t/2), 0). "
                    + "Here Λ is the von Mangoldt function. Take p = exp(|h|/2), "
                    + "q = exp(−|h|/2), x = exp(t/2)/n and y = exp(−t/2). "
                    + "After multiplication by Λ(n), the identity gives the contribution "
                    + "of n to the weighted midpoint excess. The two affine terms in the "
                    + "minimum are positive exactly when exp(t−|h|) < n < exp(t+|h|). "
                    + "The weighted contribution is positive precisely for prime powers in "
                    + "this open interval and vanishes at either endpoint. For h = 0 the "
                    + "interval is empty and every contribution vanishes."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("R"))), body);

    private static Formula AtMost(Formula lhs, Formula rhs) =>
        new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs);

    private static Formula And(Formula lhs, Formula rhs) =>
        new Formula.Logic(lhs, FormulaLogicOperator.And, rhs);

    private static Formula PositivePart(Formula value) => Call("max", value, D(0));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var q = F.Id("q");
        var x = F.Id("x");
        var y = F.Id("y");
        var first = Subtract(Multiply(p, x), Multiply(q, y));
        var second = Subtract(Multiply(q, x), Multiply(p, y));
        var lhs = Subtract(Add(PositivePart(first), PositivePart(second)),
            Multiply(Seq(Open, Add(p, q), Close), PositivePart(Subtract(x, y))));
        var rhs = PositivePart(Call("min", first, Subtract(Multiply(p, y), Multiply(q, x))));
        var conditions = And(AtMost(D(0), q), And(AtMost(q, p), AtMost(D(0), y)));
        var identity = new Formula.Relation(lhs, FormulaRelationOperator.Equal, rhs);
        return Disp(All("p", All("q", All("x", All("y",
            new Formula.Logic(conditions, FormulaLogicOperator.Implies, identity))))));
    }
}
