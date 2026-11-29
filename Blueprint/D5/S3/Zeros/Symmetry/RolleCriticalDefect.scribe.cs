using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Symmetry;

internal sealed class RolleCriticalDefectDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Symmetry/RolleCriticalDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real-root multiplicities and explicit nonnegative critical defects satisfy an exact Rolle count.",
        H("Multiplicity-Resolved Rolle Defects"),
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
                DescribeId.Create("laguerre-tower-root-deficit"),
                DeclarationHandle.Create(Prefix + "laguerre_tower_unbounded_root_defect"),
                H("An unbounded obstruction to first Laguerre tests"),
                StatementSource.FromAuthor(TowerFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set P(m,b)=X^(2m)-b for a positive integer m and a positive real b. "
                        + "Write J(q,j) for the jth formal derivative of q, and "
                        + "L(q,x)=q'(x)^2-q(x)q''(x). Every member has degree 2m and "
                        + "exactly two real roots counted with multiplicity, while "
                        + "L(J(P(m,b),j),x) is nonnegative for every derivative order and "
                        + "every real x. Thus the deficit of real roots is 2m-2 and is "
                        + "unbounded. For m at least two these polynomials are not real-rooted. "
                        + "The degree-two endpoint is included.")),
                    Paragraph(Text(
                        "At derivative order zero, writing n=2m gives "
                        + "L(P,x)=n x^(n-2)(x^n+(n-1)b), a product of nonnegative factors. "
                        + "Every positive derivative is a scalar monomial. For a monomial "
                        + "a X^d with d positive its Laguerre expression is "
                        + "a^2 d x^(2d-2), and constants give zero. The unique critical "
                        + "point of P is zero, of multiplicity 2m-1. Its critical value "
                        + "is negative and its first nonzero derivative value is positive, "
                        + "so its exact Rolle defect is 2m-2. The root-count identity "
                        + "above therefore gives two real roots. The first Laguerre inequalities "
                        + "at every derivative order are therefore insufficient to force "
                        + "real-rootedness. This makes no claim against the full generalized Laguerre or "
                        + "all-degree Jensen hyperbolicity criteria."))),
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
    private static Formula TowerFormula()
    {
        var m = F.Id("m"); var b = F.Id("b"); var j = F.Id("j"); var x = F.Id("x");
        var p = Call("P", m, b);
        return Disp(All("m", Seq(Mathbb, Grp(F.Id("N"))), All("b", Real,
            Seq(D(1), Sp, Le, Sp, m, Sp, Land, Sp, D(0), Sp, Lt, Sp, b,
                Sp, Rightarrow, Sp, Call("natDegree", p), Sp, Eq, Sp, D(2), m,
                Sp, Land, Sp, Call("R", p), Sp, Eq, Sp, D(2), Sp, Land, Sp,
                All("j", Seq(Mathbb, Grp(F.Id("N"))), All("x", Real,
                    Seq(D(0), Sp, Le, Sp, Call("L", Call("J", p, j), x))))))));
    }

}
