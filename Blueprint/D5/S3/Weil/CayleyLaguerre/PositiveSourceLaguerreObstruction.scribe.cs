using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class PositiveSourceLaguerreObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One positive even four-atom probability source violates the second Laguerre inequality in every degree at least three.",
        H("A uniform positive-source obstruction for even-square Jensen rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("source-moment"),
                DeclarationHandle.Create(Prefix + "sourceMoment"),
                H("Paired atomic moments"), StatementSource.FromAuthor(MomentFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The source places mass w(i)/2 at each of a(i) and -a(i). "
                    + "Positive weights with sum one therefore describe an even probability measure; "
                    + "coincident atoms are allowed. The formula is its moment of order 2k, "
                    + "expressed as a finite integral. All its moments exist."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("source-jensen"),
                DeclarationHandle.Create(Prefix + "sourceJensen"),
                H("The normalized even-square row"), StatementSource.FromAuthor(JensenFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here J is the binomial Jensen polynomial jensenPolynomial, with shift zero. "
                    + "Its input at index k is k! times the even moment divided by (2k)!. "
                    + "Composition with X/d gives coefficients (d falling k) m(k)/(d^k (2k)!). "
                    + "This is the even-square source convention of NormalizedJensenDegreeLowering, "
                    + "with arbitrary finite source moments in place of the fixed theta moments. "
                    + "It is not the full Taylor cosine Jensen convention."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed universal source supplier"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "B(p)=3(p'')^2-4p'p'''+p p'''' is secondLaguerreNumerator, "
                    + "twelve times the second generalized Laguerre expression. The assertion asks "
                    + "whether every positive even finite probability source has even one degree "
                    + "d at least three with B(P_d)(0) nonnegative. The proposed degree may "
                    + "depend on the source; its negation exhibits one source failing every degree."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("One fixed source obstructs every degree"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Choose paired weights (1/82,81/82) and radii (3,1). The four masses "
                        + "are 1/164 at each of 3 and -3 and 81/164 at each of 1 and -1. "
                        + "The first five even moments are 1,45/41,81/41,405/41,81. "
                        + "For every d at least three the exact value is "
                        + "B(P_d)(0)=-27(d-1)(892d^2-680d-5043)/(470680d^3). "
                        + "Writing d=n+3 changes the quadratic factor to "
                        + "892n^2+4672n+945, which is strictly positive for every natural n. "
                        + "Thus one fixed probability measure defeats every admissible degree, "
                        + "rather than merely a finite list of degrees. The threshold is sharp: at degree three "
                        + "the value is -27/6724, whereas every polynomial of degree at most two has "
                        + "B(p)(0)=3(p''(0))^2 nonnegative.")),
                    Paragraph(Text(
                        "The polynomial derivatives are obtained from the coefficients of the existing "
                        + "Jensen transform. Only orders zero through four enter B, but the degree "
                        + "is unrestricted. This excludes a supplier based solely on positivity "
                        + "and evenness of the source. It neither refutes a theta-specific relation "
                        + "nor proves a bound on the de Bruijn-Newman constant. Csordas, "
                        + "Fourier transforms of positive definite kernels and the Riemann xi-Function, "
                        + "arXiv:1309.0055, Theorems 3.5 and 3.7, distinguishes kernel admissibility "
                        + "from the additional positive-definiteness conditions. No priority claim "
                        + "for that distinction or for generalized Laguerre inequalities is made."))),
                DescribeRole.Theorem))));

    private static Formula Natural => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Call(string name, params Formula[] args)
    {
        Formula joined = args[0];
        for (var i = 1; i < args.Length; i++) joined = Seq(joined, Comma, Sp, args[i]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, joined, Close);
    }
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, type, Comma, Sp, body);
    private static Formula Fn(Formula n) => Seq(Call("Fin", n), Sp, Rightarrow, Sp, Real);
    private static Formula Eqn(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula Parenthesized(Formula a) => Seq(Open, a, Close);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(Parenthesized(a), b);
    private static Formula Sum(Formula n, Formula body) =>
        Call("sum", Call("Fin", n), Seq(F.Id("i"), Sp, Mapsto, Sp, body));

    private static Formula MomentFormula()
    {
        Formula n = F.Id("n"), w = F.Id("w"), a = F.Id("a"), k = F.Id("k"), i = F.Id("i");
        var exponent = Seq(D(2), Sp, k);
        var term = Seq(new Formula.Fraction(Call("w", i), D(2)), Sp,
            Parenthesized(Seq(Pow(Call("a", i), exponent), Sp, Plus, Sp,
                Pow(new Formula.Negate(Call("a", i)), exponent))));
        return Disp(All("n", Natural, All("w", Fn(n), All("a", Fn(n), All("k", Natural,
            Eqn(Call("sourceMoment", w, a, k), Sum(n, term)))))));
    }

    private static Formula JensenFormula()
    {
        Formula n = F.Id("n"), w = F.Id("w"), a = F.Id("a"), d = F.Id("d"), k = F.Id("k");
        var gamma = Seq(k, Sp, Mapsto, Sp, Call("factorial", k), Sp,
            new Formula.Fraction(Call("sourceMoment", w, a, k),
                Call("factorial", Seq(D(2), Sp, k))));
        var linear = Seq(Call("C", Call("inv", d)), Sp, F.Id("X"));
        return Disp(All("n", Natural, All("w", Fn(n), All("a", Fn(n), All("d", Natural,
            Eqn(Call("sourceJensen", w, a, d),
                Call("comp", Call("jensenPolynomial", gamma, d, D(0)), linear)))))));
    }

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("n"), w = F.Id("w"), a = F.Id("a"), d = F.Id("d");
        var positive = All("i", Call("Fin", n), Seq(D(0), Sp, Lt, Sp, Call("w", F.Id("i"))));
        var normalized = Eqn(Sum(n, Call("w", F.Id("i"))), D(1));
        var value = Call("eval", Call("secondLaguerreNumerator", Call("sourceJensen", w, a, d)), D(0));
        var exists = Seq(Exists, Sp, d, InMacro, Sp, Natural, Comma, Sp,
            Parenthesized(Seq(D(3), Sp, Le, Sp, d, Sp, Land, Sp, D(0), Sp, Le, Sp, value)));
        var universal = All("n", Natural, All("w", Fn(n), All("a", Fn(n),
            Seq(Parenthesized(positive), Sp, Rightarrow, Sp, Parenthesized(normalized), Sp,
                Rightarrow, Sp, Parenthesized(exists)))));
        return Disp(Seq(F.Id("claim"), Sp, Iff, Sp, Parenthesized(universal)));
    }
}
