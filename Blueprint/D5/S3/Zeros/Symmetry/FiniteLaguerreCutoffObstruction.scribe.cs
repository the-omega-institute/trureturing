using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Symmetry;

internal sealed class FiniteLaguerreCutoffObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No fixed finite initial segment of the generalized Laguerre inequalities detects every nonreal zero, even for nonzero even real polynomials and tests at every real center.",
        H("Finite all-center Laguerre tests are insufficient"),
        Blocks(
            Describe.Lean(DescribeId.Create("vertical-product"),
                DeclarationHandle.Create(Prefix + "verticalProduct"),
                H("The actual vertical product"),
                StatementSource.FromAuthor(VerticalFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The real polynomial p is mapped to complex coefficients before composition. "
                    + "The displayed identity evaluates the vertical-product polynomial at the complex argument Y; "
                    + "this argument is distinct from its formal polynomial indeterminate. "
                    + "Write V_p(x,y) for that evaluation. For real x and y it is the squared complex modulus of p(x+iy). "
                    + "Its odd coefficients vanish, and the coefficient of Y^(2k) is real and equals "
                    + "the generalized Laguerre expression L_k(x)=sum from j=0 to 2k of "
                    + "(-1)^(j+k) p^(j)(x)p^(2k-j)(x)/(j!(2k-j)!). "
                    + "The formal tests use the even coefficients of the complete product itself; "
                    + "they do not use positive derivative shifts or an even-square Jensen convention."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("A proposed fixed finite cutoff"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cutoff N is chosen before p. Every real center is retained. "
                    + "The conclusion requires that each complex zero has zero imaginary part. "
                    + "There is no degree bound, simplicity condition, or assumption of the Riemann hypothesis."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A counterfamily for every cutoff"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a proposed cutoff N choose p_N(z)=z^(2N)(z^2+1). It is nonzero and even, "
                        + "and p_N(i)=0. With a=x^2 and s=Y^2, its exact vertical product is "
                        + "(a+s)^(2N)((a+1)^2+2(a-1)s+s^2). Equivalently it is "
                        + "(a+s)^(2N+2)+(2a+1)(a+s)^(2N)-2s(a+s)^(2N). "
                        + "For k>=1 and k<=N its coefficient is "
                        + "binom(2N+2,k)a^(2N+2-k)+binom(2N,k)a^(2N-k) "
                        + "+2[binom(2N,k)-binom(2N,k-1)]a^(2N+1-k). "
                        + "Each term is nonnegative: a>=0 and the adjacent binomial coefficients "
                        + "are increasing up to their midpoint. The coefficient at k=0 is also nonnegative. "
                        + "The proof includes N=0 and x=0. At x=0 the full product is "
                        + "s^(2N)(1-s)^2, so the coefficient of s^(2N+1), equivalently Y^(4N+2), is -2.")),
                    Paragraph(Text(
                        "Thus all centers do not compensate for a fixed finite Laguerre order. "
                        + "A real-zero certificate must retain unbounded order, a degree-dependent cutoff, "
                        + "or additional source information. The repeated real zero at the origin is permitted; "
                        + "the theorem makes no assertion about a class restricted to simple zeros. "
                        + "This is a polynomial obstruction to a proposed analytic mechanism, not a theorem "
                        + "about the xi heat family's coefficients or the de Bruijn-Newman constant. "
                        + "For the classical coefficient identity see Csordas, Fourier transforms of positive "
                        + "definite kernels and the Riemann xi-function, arXiv:1309.0055v2, Remark 2.5, "
                        + "equation (2.11). No literature priority claim is made for this counterfamily."))),
                DescribeRole.Theorem))));
    private static Formula Natural => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula All(string n, Formula type, Formula f) =>
        Seq(Forall, Sp, F.Id(n), InMacro, Sp, type, Comma, Sp, f);
    private static Formula Call(string name, params Formula[] args)
    {
        Formula joined = args[0];
        for (var i = 1; i < args.Length; i++) joined = Seq(joined, Comma, Sp, args[i]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, joined, Close);
    }
    private static Formula VerticalFormula()
    {
        Formula p = F.Id("p"), x = F.Id("x"), y = F.Id("Y");
        var mapped = Call("map", F.Id("ofRealHom"), p);
        var center = Call("ofReal", x);
        var iy = Seq(F.Id("i"), Sp, y);
        return Disp(All("p", Call("Polynomial", Real), All("x", Real, All("Y", Complex,
            Seq(Call("eval", Call("verticalProduct", p, x), y), Sp, Eq, Sp,
                Call("eval", mapped, Seq(center, Sp, Plus, Sp, iy)), Sp,
                Call("eval", mapped, Seq(center, Sp, Minus, Sp, iy)))))));
    }
    private static Formula ClaimFormula()
    {
        Formula p = F.Id("p"), x = F.Id("x"), k = F.Id("k"), n = F.Id("N");
        var even = All("x", Real, Seq(Call("eval", p, new Formula.Negate(x)), Sp, Eq, Sp, Call("eval", p, x)));
        var value = Call("Re", Call("coeff", Call("verticalProduct", p, x), Seq(D(2), Sp, k)));
        var tests = All("x", Real, All("k", Natural,
            Seq(k, Sp, Le, Sp, n, Sp, Rightarrow, Sp, D(0), Sp, Le, Sp, value)));
        var mapped = Call("map", F.Id("ofRealHom"), p);
        var roots = All("z", Complex, Seq(
            Call("eval", mapped, F.Id("z")), Sp, Eq, Sp, D(0), Sp, Rightarrow, Sp,
            Call("Im", F.Id("z")), Sp, Eq, Sp, D(0)));
        var conclusion = All("p", Call("Polynomial", Real), Seq(
            new Formula.Not(Seq(p, Sp, Eq, Sp, D(0))), Sp, Rightarrow, Sp,
            Par(even), Sp, Rightarrow, Sp, Par(tests), Sp, Rightarrow, Sp,
            roots));
        return Disp(Seq(F.Id("claim"), Sp, Iff, Sp, Exists, Sp, n, InMacro, Sp, Natural, Comma, Sp, conclusion));
    }

}
