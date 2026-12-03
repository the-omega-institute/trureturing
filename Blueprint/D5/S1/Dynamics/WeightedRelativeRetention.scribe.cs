using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics;

internal sealed class WeightedRelativeRetentionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic loss before a threshold and a contracting defect afterwards give a uniform relative lower bound.",
        H("Weighted relative retention"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-relative-retention"),
                DeclarationHandle.Create("D5/S1/Dynamics/WeightedRelativeRetention.uniform_relative_retention"),
                H("Retention without a common entry time"),
                StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let 0<a<=1, 0<h<=1, gamma>1, 0<=q<1, tau<=1 and L,K>=0. "
                        + "Set S=L*tau^2/(1-(gamma^(-1))^2)+K*sqrt(1-tau)/(1-sqrt(q)), "
                        + "and C=a*h*exp(-S/a). The coefficient satisfies 0<C<=1.")),
                    Paragraph(Text("For arbitrary real sequences H and t assume 0<H(0)<=1 and "
                        + "a*H(n)<=H(n+1)<=H(n) globally. Only when H(n)<=h require t(n)>=0. "
                        + "There, while t(n)<tau, require gamma*t(n)<=t(n+1) and "
                        + "H(n)-H(n+1)<=L*t(n)^2*H(n). At or above tau require "
                        + "1-t(n+1)<=q*(1-t(n)) and "
                        + "H(n)-H(n+1)<=K*sqrt(1-t(n))*H(n). Then C*H(0)<=H(n) for every natural n.")),
                    Paragraph(Text("Put r=1/gamma. For a prefix ending at k before entry, induction gives "
                        + "sum_(j<=k) t(j)^2<=t(k)^2/(1-r^2): each preceding square is at most "
                        + "r^2 times the following square. A nonempty stopped prefix has "
                        + "0<=t(k)<tau at its last index, supplying the nonnegativity of tau "
                        + "needed to compare their squares. An empty prefix has zero energy for every tau. "
                        + "Hence every stopped prefix has quadratic energy at most tau^2/(1-r^2), "
                        + "independently of its length and of the next value's overshoot.")),
                    Paragraph(Text("Every height is positive. Write c(n)=(H(n)-H(n+1))/(a*H(n)). "
                        + "The one-step floor implies 1/H(n+1)<=(1+c(n))/H(n). "
                        + "Discrete Gronwall and the stopped quadratic estimate bound reciprocal growth "
                        + "before entry by exp(L*tau^2/(a*(1-r^2))). "
                        + "After entry, UniformRelativeRetention.tail_lower gives the factor "
                        + "exp(-K*sqrt(1-tau)/(a*(1-sqrt(q)))). For each finite horizon, either "
                        + "entry has already occurred and these two factors multiply, or the entire "
                        + "prefix remains below tau and its bound alone suffices.")),
                    Paragraph(Text("At the first entrance j into H<=h, either j=0 or the preceding "
                        + "height exceeds h and H(j)>=a*h. The condition H(0)<=1 transfers the local "
                        + "bound with the relative factor a*h. Before that crossing, H(n)>h "
                        + "already implies the asserted estimate.")),
                    Paragraph(Text("Angular entry need never occur: identically zero progress remains "
                        + "below any positive tau, and its quadratic-loss premise forces zero height loss "
                        + "on the strip. If tau<=0, nonnegative progress is already at or above tau "
                        + "throughout the strip. If the heights never enter H<=h, the bound before "
                        + "that crossing applies at every horizon.")),
                    Paragraph(Text("There is no assumed common entry time, positive uniform floor "
                        + "on t(0), upper bound on t, or convergence premise. Real square root "
                        + "is zero on negative arguments, so overshoots beyond one are included. "
                        + "The endpoints q=0, tau=1, a=1, zero progress and zero loss coefficients remain in scope. "
                        + "A matrix application must separately verify these scalar inequalities "
                        + "for its actual trajectories; the scalar conclusion alone does not establish that correspondence."))),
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
        var a = F.Id("a"); var h = F.Id("h"); var gamma = F.Id("gamma");
        var q = F.Id("q"); var tau = F.Id("tau"); var l = F.Id("L"); var k = F.Id("K");
        var s = F.Id("S"); var c = F.Id("C");
        var budget = F.Seq(
            new Formula.Fraction(F.Seq(l, F.Sp, tau, F.Caret, F.Grp(F.D(2))),
                F.Seq(F.D(1), F.Minus, F.Open, gamma, F.Caret, F.Grp(F.Minus, F.D(1)),
                    F.Close, F.Caret, F.Grp(F.D(2)))), F.Plus,
            new Formula.Fraction(F.Seq(k, F.Sp, F.Sqrt, F.Grp(F.D(1), F.Minus, tau)),
                F.Seq(F.D(1), F.Minus, F.Sqrt, F.Grp(q))));
        var coefficient = F.Seq(a, F.Sp, h, F.Sp, F.Exp, F.Open,
            new Formula.Fraction(F.Seq(F.Minus, s), a), F.Close);
        var parameters = And(
            F.Seq(F.D(0), F.Lt, a, F.Leq, F.Sp, F.D(1)),
            F.Seq(F.D(0), F.Lt, h, F.Leq, F.Sp, F.D(1)),
            F.Seq(F.D(1), F.Lt, gamma),
            F.Seq(F.D(0), F.Leq, F.Sp, q, F.Lt, F.D(1)),
            F.Seq(tau, F.Leq, F.Sp, F.D(1)),
            F.Seq(F.D(0), F.Leq, F.Sp, l), F.Seq(F.D(0), F.Leq, F.Sp, k));
        var strip = F.Seq(hn, F.Leq, F.Sp, h);
        var below = And(strip, F.Seq(tn, F.Lt, tau));
        var above = And(strip, F.Seq(tau, F.Leq, F.Sp, tn));
        var orbit = And(
            F.Seq(F.D(0), F.Lt, h0, F.Leq, F.Sp, F.D(1)),
            All("n", natural, F.Seq(a, F.Sp, hn, F.Leq, F.Sp, hn1, F.Leq, F.Sp, hn)),
            All("n", natural, Implies(strip, F.Seq(F.D(0), F.Leq, F.Sp, tn))),
            All("n", natural, Implies(below, F.Seq(gamma, F.Sp, tn, F.Leq, F.Sp, tn1))),
            All("n", natural, Implies(below, F.Seq(hn, F.Minus, hn1, F.Leq, F.Sp,
                l, F.Sp, tn, F.Caret, F.Grp(F.D(2)), F.Sp, hn))),
            All("n", natural, Implies(above, F.Seq(F.D(1), F.Minus, tn1, F.Leq, F.Sp,
                q, F.Open, F.D(1), F.Minus, tn, F.Close))),
            All("n", natural, Implies(above, F.Seq(hn, F.Minus, hn1, F.Leq, F.Sp,
                k, F.Sp, F.Sqrt, F.Grp(F.D(1), F.Minus, tn), F.Sp, hn))));
        var conclusion = And(F.Seq(F.D(0), F.Lt, c, F.Leq, F.Sp, F.D(1)),
            All("H", F.Seq(natural, F.To, real),
            All("t", F.Seq(natural, F.To, real), Implies(orbit,
                All("n", natural, F.Seq(c, F.Sp, h0, F.Leq, F.Sp, hn))))));
        var result = All("S", real, All("C", real,
            Implies(And(F.Seq(s, F.Eq, budget), F.Seq(c, F.Eq, coefficient)),
                Implies(parameters, conclusion))));
        foreach (var name in new[] { "K", "L", "tau", "q", "gamma", "h", "a" })
            result = All(name, real, result);
        return F.Disp(result);
    }
}
