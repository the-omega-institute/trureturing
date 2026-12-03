using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Symmetry;

internal sealed class RolleCriticalDefectDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Symmetry/RolleCriticalDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two weak Laguerre tests along the finite derivative tower force real splitting.",
        H("Two-Level Laguerre Splitting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-defect"),
                DeclarationHandle.Create(Prefix + "criticalDefect"),
                H("A nonnegative defect at each critical point"),
                StatementSource.FromAuthor(DefectFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write D(p)=p', K(p,r) for the multiplicity of r in p', and H(p,r) "
                    + "for the value at r of the K(p,r)th derivative of p'. Thus H is the "
                    + "first nonzero derivative value when p' is a nonzero polynomial. "
                    + "The natural number E(p,r) is criticalDefect. The operation ite "
                    + "selects its second or third argument according to its first. "
                    + "The floor is natural division by two. Common roots have defect "
                    + "zero. Noncritical points also have defect zero. At a nonzero "
                    + "critical value of even multiplicity k the defect is k. For odd "
                    + "k it is k+1 when p(r)H(p,r) is positive and k-1 when it is negative."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exact-rolle-defect-count"),
                DeclarationHandle.Create(Prefix + "roots_card_add_critical_defect"),
                H("Exact accounting without simple critical points"),
                StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here R(q) counts all real roots of q with algebraic multiplicity, "
                        + "and C(q) is its finite set of distinct real roots. The polynomial "
                        + "p is any nonconstant real polynomial, with either sign of its "
                        + "leading coefficient. Neither p nor its derivative is assumed "
                        + "real-rooted. Every defect is an even natural number. The "
                        + "linear case has an empty critical sum and exactly one real root.")),
                    Paragraph(Text(
                        "The Cauchy index of p'/p is the number of distinct real roots "
                        + "of p. Whole-line index reciprocity shows that this count plus "
                        + "the index of p/p' is one: the degree sum is odd and the leading "
                        + "coefficient signs of p and p' agree. The existing one-sided "
                        + "polynomial signs and Cauchy-index theorems supply this step. "
                        + "At a common root the multiplicities of p and p' differ by one "
                        + "and the index of p/p' has zero jump. At every other point the "
                        + "defect equals the derivative multiplicity plus that jump. "
                        + "Summing this pointwise balance over the union of the two "
                        + "finite real-root sets proves the natural-number identity.")),
                    Paragraph(Text(
                        "The proof uses classical Sturm-Cauchy index methods. Related "
                        + "literature on nonreal-zero counts includes Ki and Kim, "
                        + "On the number of nonreal zeros of real entire "
                        + "functions and the Fourier-Polya conjecture, Duke Mathematical "
                        + "Journal 104, pages 45-73, "
                        + "https://doi.org/10.1215/S0012-7094-00-10413-9. The theorem "
                        + "isolates the missing critical-point conditions in polynomial "
                        + "Jensen and heat-flow applications. It supplies no estimate "
                        + "of those critical values for the theta heat source and no "
                        + "bound on the de Bruijn-Newman constant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("first-laguerre-polynomial"),
                DeclarationHandle.Create(Prefix + "firstLaguerre"),
                H("The first Laguerre polynomial"),
                StatementSource.FromAuthor(LaguerreFormula(false)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write D(q) for the formal derivative, A(q) for firstLaguerre(q), "
                    + "and J(p,j) for the jth formal derivative of p. The first generalized "
                    + "Laguerre expression is A(q)(x)=q'(x)^2-q(x)q''(x)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("second-laguerre-polynomial"),
                DeclarationHandle.Create(Prefix + "secondLaguerreNumerator"),
                H("The second Laguerre numerator"),
                StatementSource.FromAuthor(LaguerreFormula(true)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write B(q) for secondLaguerreNumerator(q). The second generalized "
                    + "Laguerre expression is B(q)/12; keeping its integer numerator "
                    + "does not change nonnegativity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("two-level-laguerre-splitting"),
                DeclarationHandle.Create(Prefix + "splits_of_two_laguerre_tower"),
                H("Two weak tests along the derivative tower suffice"),
                StatementSource.FromAuthor(TowerFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a real polynomial p of actual degree N, assume A(J(p,j))(x) "
                        + "is nonnegative for all real x whenever j+2 is at most N, and "
                        + "B(J(p,j))(x) is nonnegative whenever j+4 is at most N. Then p "
                        + "splits over the reals. Zero polynomials, constants, linear "
                        + "polynomials and repeated roots are included. The zero polynomial splits "
                        + "by the algebraic convention; the equivalent description that all complex "
                        + "zeros are real requires p to be nonzero. The degree cutoffs "
                        + "avoid truncated subtraction and omit derivative levels unnecessary for the induction.")),
                    Paragraph(Text(
                        "The decisive local step excludes a repeated root r of p' with "
                        + "p(r) nonzero. If its multiplicity is two, A(p) vanishes at r "
                        + "but has nonzero derivative, contradicting a local minimum. If "
                        + "its multiplicity k is at least three, factor A(p)=(X-r)^(k-1)v "
                        + "and B(p)=(X-r)^(k-3)w. Their residual values satisfy "
                        + "w(r)=-(k-1)(k-2)v(r) with v(r) nonzero. Continuity from the "
                        + "right and the two nonnegative expressions force both residual "
                        + "values to be nonnegative, a contradiction.")),
                    Paragraph(Text(
                        "Induct on actual degree. The derivative inherits the two tests "
                        + "and splits by induction. Every repeated critical root is common, "
                        + "and at a simple critical root A(p)(r)=-p(r)p''(r) is nonnegative. "
                        + "Thus every critical defect vanishes. The exact Rolle identity "
                        + "gives R(p)=R(p')+1=N, which is equivalent to real splitting.")),
                    Paragraph(Text(
                        "Chamberland, When Are All the Zeros of a Polynomial Real and "
                        + "Distinct?, American Mathematical Monthly 127 (2020), 449-451, "
                        + "https://chamberland.math.grinnell.edu/papers/zeros4.pdf, "
                        + "gives a related strict first-level criterion. Weak first-level "
                        + "tests alone fail, for example for X^4-1. The second-level test "
                        + "here controls flat critical points. This finite-polynomial "
                        + "sufficiency theorem assumes no Riemann hypothesis. Applying "
                        + "it to theta-source Jensen polynomials requires an independent "
                        + "supplier of both inequalities at every required derivative level; "
                        + "no such theta estimate or de Bruijn-Newman bound is asserted."))),
                DescribeRole.Theorem))));

    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Poly => Seq(Real, OpenBracket, F.Id("X"), CloseBracket);
    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, domain, Comma, Sp, body);
    private static Formula Call(string name, params Formula[] args)
    {
        var body = args[0];
        for (var j = 1; j < args.Length; j++) body = Seq(body, Comma, Sp, args[j]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, body, Close);
    }
    private static Formula Eval(Formula p, Formula r) => Seq(p, Open, r, Close);
    private static Formula DefectFormula()
    {
        var p = F.Id("p"); var r = F.Id("r"); var k = Call("K", p, r);
        var positive = Seq(Call("Odd", k), Sp, Land, Sp,
            D(0), Sp, Lt, Sp, Eval(p, r), Call("H", p, r));
        var floor = Seq(Lfloor, Sp, new Formula.Fraction(k, D(2)), Rfloor);
        return Disp(All("p", Poly, All("r", Real,
            Seq(Call("E", p, r), Sp, Eq, Sp,
                Call("ite", Seq(Eval(p, r), Sp, Eq, Sp, D(0)), D(0),
                    Seq(D(2), floor, Sp, Plus, Sp, Call("ite", positive, D(2), D(0))))))));
    }
    private static Formula CountFormula()
    {
        var p = F.Id("p"); var r = F.Id("r"); var dp = Call("D", p);
        var sum = Seq(Sum, Underscore, Grp(r, Sp, InMacro, Sp, Call("C", dp)),
            Sp, Call("E", p, r));
        return Disp(All("p", Poly,
            Seq(dp, Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp,
                Call("R", p), Sp, Plus, Sp, sum, Sp, Eq, Sp,
                Call("R", dp), Sp, Plus, Sp, D(1))));
    }
    private static Formula LaguerreFormula(bool second)
    {
        var p = F.Id("p");
        var dp = Call("D", p); var ddp = Call("D", dp);
        var dddp = Call("D", ddp); var ddddp = Call("D", dddp);
        var rhs = second
            ? Seq(D(3), Seq(ddp, Caret, Grp(D(2))), Sp, Minus, Sp, D(4), dp, dddp,
                Sp, Plus, Sp, p, ddddp)
            : Seq(Seq(dp, Caret, Grp(D(2))), Sp, Minus, Sp, p, ddp);
        return Disp(All("p", Poly,
            Seq(Call(second ? "B" : "A", p), Sp, Eq, Sp, rhs)));
    }
    private static Formula TowerFormula()
    {
        var p = F.Id("p"); var j = F.Id("j"); var x = F.Id("x");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula Test(string name, byte cutoff) => All("j", naturals,
            Seq(j, Sp, Plus, Sp, D(cutoff), Sp, Le, Sp, Call("natDegree", p),
                Sp, Rightarrow, Sp, All("x", Real,
                    Seq(D(0), Sp, Le, Sp, Eval(Call(name, Call("J", p, j)), x)))));
        return Disp(All("p", Poly,
            Seq(Open, Test("A", 2), Close, Sp, Land, Sp,
                Open, Test("B", 4), Close, Sp,
                Rightarrow, Sp, Call("Splits", p))));
    }

}
