using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics;

internal sealed class UniformRelativeRetentionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local progress and a contracting defect give one explicit positive relative lower bound for every natural horizon.",
        H("Uniform relative retention"), Blocks(
            Paragraph(Text("Let 0<a<=1, 0<h<=1, 0<=q<1, tau<=1 and K>=0. "
                + "Choose a real m and a natural M with 1<M*m. This inequality already implies m>0. "
                + "Set C=a^(M+1)*h*exp(-K*sqrt(1-tau)/(a*(1-sqrt(q)))). "
                + "The same C works for all admissible real sequences H and t.")),
            Describe.Lean(DescribeId.Create("contracting-tail-lower"),
                DeclarationHandle.Create("D5/S1/Dynamics/UniformRelativeRetention.tail_lower"),
                H("Lower bound after entry"),
                StatementSource.FromAuthor(TailStatement()), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a>0, 0<=q<1, tau<=1 and K>=0, suppose every H(n)>0, "
                        + "a*H(n)<=H(n+1), and t(0)>=tau. Whenever t(n)>=tau assume "
                        + "1-t(n+1)<=q*(1-t(n)) and "
                        + "H(n)-H(n+1)<=K*sqrt(1-t(n))*H(n). Then "
                        + "H(0)*exp(-K*sqrt(1-tau)/(a*(1-sqrt(q))))<=H(n) for every n. "
                        + "Defect contraction preserves t>=tau, including overshoots. "
                        + "The square-root defects are bounded by a geometric sequence, "
                        + "and discrete Gronwall applied to reciprocal heights gives the estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-relative-retention"),
                DeclarationHandle.Create("D5/S1/Dynamics/UniformRelativeRetention.uniform_relative_retention"),
                H("An explicit coefficient independent of the entrance time"),
                StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Assume 0<H(0)<=1 and a*H(n)<=H(n+1)<=H(n). "
                        + "Only inside H(n)<=h is the progress variable required to be nonnegative. "
                        + "In that region, t increases by at least m while t<tau. Once t>=tau, "
                        + "the defect satisfies 1-t(n+1)<=q*(1-t(n)), and the relative height loss "
                        + "is at most K*sqrt(1-t(n)). The conclusion is 0<C<=1 and C*H(0)<=H(n) "
                        + "at every natural n.")),
                    Paragraph(Text("Positivity of every H(n) follows from the one-step lower bound. "
                        + "In the small-height region, avoiding t>=tau for M steps would give "
                        + "t(M)>=M*m>1>=tau. Thus the contracting region is reached within M steps. "
                        + "The sum of square-root defects after entry is bounded by "
                        + "sqrt(1-tau)/(1-sqrt(q)). Applying the discrete Gronwall inequality to "
                        + "the reciprocal heights gives the exponential factor in C. "
                        + "The preceding at most M steps contribute the factor a^M.")),
                    Paragraph(Text("The first entrance into H<=h may occur arbitrarily late. "
                        + "If it occurs after time zero, the preceding height exceeds h and the next "
                        + "height is at least a*h. Since H(0)<=1, this transfers the local estimate "
                        + "with the additional relative factor a*h. If the initial height is already "
                        + "small, the local estimate is stronger; before any entrance the height "
                        + "itself supplies the claimed bound.")),
                    Paragraph(Text("No global upper bound on t is assumed. The standard real square root "
                        + "is zero on negative arguments, so overshoots beyond one remain in scope. "
                        + "The boundary cases q=0, tau=1 and a=1 are included. "
                        + "Applications to matrix iterations must separately establish these scalar "
                        + "hypotheses for their actual state trajectories."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, Formula argument) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [argument]);

    private static Formula All(string name, Formula type, Formula body) =>
        F.Seq(F.Forall, F.Sp, F.Id(name), F.Colon, type, F.Comma, F.Sp, body);

    private static Formula And(params Formula[] parts)
    {
        var result = parts[0];
        for (var i = 1; i < parts.Length; i++)
            result = new Formula.Logic(result, FormulaLogicOperator.And, parts[i]);
        return F.Seq(F.Open, result, F.Close);
    }

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula TailStatement()
    {
        var real = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        var natural = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var n = F.Id("n"); var next = F.Seq(n, F.Plus, F.D(1));
        var a = F.Id("a"); var q = F.Id("q"); var tau = F.Id("tau"); var k = F.Id("K");
        var hn = Call("H", n); var hn1 = Call("H", next);
        var tn = Call("t", n); var tn1 = Call("t", next);
        var above = F.Seq(tau, F.Leq, F.Sp, tn);
        var premises = And(F.Seq(F.D(0), F.Lt, a),
            F.Seq(F.D(0), F.Leq, F.Sp, q, F.Lt, F.D(1)),
            F.Seq(tau, F.Leq, F.Sp, F.D(1)), F.Seq(F.D(0), F.Leq, F.Sp, k),
            All("n", natural, F.Seq(F.D(0), F.Lt, hn)),
            All("n", natural, F.Seq(a, F.Sp, hn, F.Leq, F.Sp, hn1)),
            All("n", natural, Implies(above, F.Seq(F.D(1), F.Minus, tn1, F.Leq, F.Sp,
                q, F.Open, F.D(1), F.Minus, tn, F.Close))),
            All("n", natural, Implies(above, F.Seq(hn, F.Minus, hn1, F.Leq, F.Sp,
                k, F.Sp, F.Sqrt, F.Grp(F.D(1), F.Minus, tn), F.Sp, hn))),
            F.Seq(tau, F.Leq, F.Sp, Call("t", F.D(0))));
        var factor = F.Seq(F.Exp, F.Open,
            new Formula.Fraction(F.Seq(F.Minus, k, F.Sp, F.Sqrt, F.Grp(F.D(1), F.Minus, tau)),
                F.Seq(a, F.Open, F.D(1), F.Minus, F.Sqrt, F.Grp(q), F.Close)), F.Close);
        var result = All("H", F.Seq(natural, F.To, real),
            All("t", F.Seq(natural, F.To, real), Implies(premises,
                All("n", natural, F.Seq(Call("H", F.D(0)), F.Sp, factor, F.Leq, F.Sp, hn)))));
        foreach (var name in new[] { "K", "tau", "q", "a" }) result = All(name, real, result);
        return F.Disp(result);
    }

    private static Formula Statement()
    {
        var real = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        var natural = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var n = F.Id("n");
        var next = F.Seq(n, F.Plus, F.D(1));
        var hn = Call("H", n);
        var hn1 = Call("H", next);
        var tn = Call("t", n);
        var tn1 = Call("t", next);
        var h0 = Call("H", F.D(0));
        var a = F.Id("a");
        var h = F.Id("h");
        var q = F.Id("q");
        var tau = F.Id("tau");
        var k = F.Id("K");
        var m = F.Id("m");
        var c = F.Id("C");
        var rootDefect = F.Seq(F.Sqrt, F.Grp(F.D(1), F.Minus, tau));
        var coefficient = F.Seq(a, F.Caret, F.Grp(F.Id("M"), F.Plus, F.D(1)),
            F.Sp, h, F.Sp, F.Exp, F.Open,
            new Formula.Fraction(F.Seq(F.Minus, k, F.Sp, rootDefect),
                F.Seq(a, F.Open, F.D(1), F.Minus, F.Sqrt, F.Grp(q), F.Close)), F.Close);
        var parameters = And(
            F.Seq(F.D(0), F.Lt, a, F.Leq, F.Sp, F.D(1)),
            F.Seq(F.D(0), F.Lt, h, F.Leq, F.Sp, F.D(1)),
            F.Seq(F.D(0), F.Leq, F.Sp, q, F.Lt, F.D(1)),
            F.Seq(tau, F.Leq, F.Sp, F.D(1)), F.Seq(F.D(0), F.Leq, F.Sp, k),
            F.Seq(F.D(1), F.Lt, F.Id("M"), F.Sp, m));
        var strip = F.Seq(hn, F.Leq, F.Sp, h);
        var orbit = And(
            F.Seq(F.D(0), F.Lt, h0, F.Leq, F.Sp, F.D(1)),
            All("n", natural, F.Seq(a, F.Sp, hn, F.Leq, F.Sp, hn1, F.Leq, F.Sp, hn)),
            All("n", natural, Implies(strip, F.Seq(F.D(0), F.Leq, F.Sp, tn))),
            All("n", natural, Implies(And(strip, F.Seq(tn, F.Lt, tau)),
                F.Seq(tn, F.Plus, m, F.Leq, F.Sp, tn1))),
            All("n", natural, Implies(And(strip, F.Seq(tau, F.Leq, F.Sp, tn)),
                F.Seq(F.D(1), F.Minus, tn1, F.Leq, F.Sp, q, F.Open,
                    F.D(1), F.Minus, tn, F.Close))),
            All("n", natural, Implies(And(strip, F.Seq(tau, F.Leq, F.Sp, tn)),
                F.Seq(hn, F.Minus, hn1, F.Leq, F.Sp, k, F.Sp,
                    F.Sqrt, F.Grp(F.D(1), F.Minus, tn), F.Sp, hn))));
        var conclusion = And(F.Seq(F.D(0), F.Lt, c, F.Leq, F.Sp, F.D(1)),
            All("H", F.Seq(natural, F.To, real),
            All("t", F.Seq(natural, F.To, real),
                Implies(orbit, All("n", natural, F.Seq(c, F.Sp, h0, F.Leq, F.Sp, hn))))));
        var result = All("C", real,
            Implies(F.Seq(c, F.Eq, coefficient), Implies(parameters, conclusion)));
        result = All("M", natural, result);
        foreach (var name in new[] { "m", "K", "tau", "q", "h", "a" })
            result = All(name, real, result);
        return F.Disp(result);
    }

}
