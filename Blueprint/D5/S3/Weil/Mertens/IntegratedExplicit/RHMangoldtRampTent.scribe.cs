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
            DeclarationHandle.Create(Prefix + "ramp_midpoint_excess_and_uniform_domain"),
            H("Exact weighted midpoint excess"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For arbitrary real p, q, y and x, write A=px−qy, B=py−qx, "
                    + "s=p+q and z=x−y. Write u₊=max(u,0) and T(p,q,y,x)=min(A,B)₊. "
                    + "The excess E(p,q,x,y) is A₊+(−B)₊−s z₊. Its pointwise difference "
                    + "from T is the sum (−max(A,B))₊ + (−s)₊ |z|.")),
                Paragraph(Text("For fixed p,q,y the excess equals the tent at every real "
                    + "observation exactly when p and q are nonnegative and (p−q)y≥0. "
                    + "At x=y both affine values equal (p−q)y. To the right the first has "
                    + "slope p, and to the left the second has slope −q. A negative p or q "
                    + "eventually violates the equality on its respective half-line. "
                    + "Conversely the three inequalities keep the appropriate affine value "
                    + "nonnegative on each half-line. For p=1,q=2,y=−1 the identity holds "
                    + "for every x and both sides equal one at x=−1.")),
                Paragraph(Text("At a single x the nonnegative corrections vanish exactly "
                    + "when max(A,B)≥0 and either s≥0 or x=y. For p=2,q=1,y=1 the excess "
                    + "is zero at x=1/2 and x=2, and equals one at x=1.")),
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
        var z = F.Id("z");
        var a = Subtract(Multiply(p, x), Multiply(q, y));
        var b = Subtract(Multiply(p, y), Multiply(q, x));
        var s = Add(p, q);
        var residual = Add(PositivePart(Subtract(D(0), Call("max", a, b))),
            Multiply(PositivePart(Subtract(D(0), s)), Call("abs", Subtract(x, y))));
        Formula Equal(Formula l, Formula r) => new Formula.Relation(l, FormulaRelationOperator.Equal, r);
        var point = Equal(Call("E", p, q, x, y), Add(Call("T", p, q, y, x), residual));
        var uniform = All("z", Equal(Call("E", p, q, z, y), Call("T", p, q, y, z)));
        var conditions = And(AtMost(D(0), p), And(AtMost(D(0), q),
            AtMost(D(0), Multiply(Seq(Open, Subtract(p, q), Close), y))));
        return Disp(All("p", All("q", All("y", All("x",
            And(point, new Formula.Logic(uniform, FormulaLogicOperator.Iff, conditions)))))));
    }
}
