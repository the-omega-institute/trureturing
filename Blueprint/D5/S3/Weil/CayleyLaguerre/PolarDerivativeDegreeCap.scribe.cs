using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class PolarDerivativeDegreeCapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real degree cap controls polar differentiation in a closed half-plane.",
        H("Degree Caps and Polar Derivatives"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polar-degree-cap"),
                DeclarationHandle.Create(Prefix + "polar_derivative_upper"),
                H("Half-plane preservation with a real degree cap"),
                StatementSource.FromAuthor(PreservationFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write U(P) for the assertion that every complex evaluation zero of P "
                        + "has nonnegative imaginary part, and E(P,a,D)=DP-(X-a)P'. "
                        + "The cap D is any positive real number at least the natural degree "
                        + "of P. The pole a is strictly below the real axis. Neither simple "
                        + "zeros nor exact degree are required, and nonzero constants are included. "
                        + "U excludes the zero polynomial.")),
                    Paragraph(Text(
                        "At a point z below the axis, P(z) is nonzero. List its n roots with "
                        + "multiplicity and set u(j)=1/(z-r(j)), S=sum u(j), Q=sum abs(u(j)) squared, "
                        + "and M=abs(S) squared. Logarithmic differentiation gives S=P'(z)/P(z). "
                        + "With y=Im(z), the root enclosure gives Im(S) at least -yQ. "
                        + "The triangle inequality and Cauchy-Schwarz give M at most nQ, "
                        + "hence at most DQ. A zero of E would imply (z-a)S=D and M positive. "
                        + "Multiplying by conjugate(S) and taking imaginary parts gives "
                        + "(y-Im(a))M=-D Im(S), at most DyQ, at most yM. "
                        + "This contradicts Im(a) negative. No division by z-a occurs.")),
                    Paragraph(Text(
                        "For D=n this is the closed half-plane case of Laguerre's theorem. "
                        + "See Abdul Aziz, A new proof of Laguerre's theorem about the zeros "
                        + "of polynomials, Bulletin of the Australian Mathematical Society 33, "
                        + "pages 131-138, Theorem A and the half-plane proof on page 136, "
                        + "https://doi.org/10.1017/S0004972700002951. The argument above also "
                        + "covers real caps greater than n. This is a finite polynomial theorem; "
                        + "it supplies no initial zero enclosure for the theta heat source."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-polar-equivalence"),
                DeclarationHandle.Create(Prefix + "hyperbolic_iff_normalized_polar_upper"),
                H("An exact criterion using the true derivative"),
                StatementSource.FromAuthor(EquivalenceFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real polynomial p, pc denotes coefficientwise complexification, "
                    + "and H(p) means that every complex evaluation zero of pc(p) is real. "
                    + "For D at least the natural degree, take the real companion "
                    + "q=p'/D, with inverse zero at D=0. At D=0 the degree bound forces p "
                    + "to be constant and the polar expression is pc(p). For D positive, applying "
                    + "preservation to pc(p) at a=-i proves that H(p) "
                    + "implies U(pc(p)-(X+i)pc(q)). The reverse direction is the polar "
                    + "companion reflection theorem and needs no degree assumption. Thus "
                    + "the normalized genuine derivative gives an equivalence, retaining "
                    + "repeated roots and polynomials of degree smaller than D. The "
                    + "evaluation-zero definition makes both sides false for p=0."))),
                DescribeRole.Theorem))));

    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Poly(Formula field) => Seq(field, OpenBracket, F.Id("X"), CloseBracket);
    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, domain, Comma, Sp, body);
    private static Formula Call(string name, params Formula[] args)
    {
        var body = args[0];
        for (var j = 1; j < args.Length; j++) body = Seq(body, Comma, Sp, args[j]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, body, Close);
    }
    private static Formula PreservationFormula()
    {
        var p = F.Id("P"); var a = F.Id("a"); var d = F.Id("D");
        return Disp(All("P", Poly(Complex), All("a", Complex, All("D", Real,
            Seq(D(0), Sp, Lt, Sp, d, Sp, Land, Sp, Call("Im", a), Sp, Lt, Sp, D(0),
                Sp, Land, Sp, Call("natDegree", p), Sp, Le, Sp, d,
                Sp, Land, Sp, Call("U", p), Sp, Rightarrow, Sp, Call("U", Call("E", p, a, d)))))));
    }
    private static Formula EquivalenceFormula()
    {
        var p = F.Id("p"); var d = F.Id("D"); var x = F.Id("X");
        var q = Seq(Call("derivative", p), Slash, d);
        var e = Seq(Call("pc", p), Sp, Minus, Sp, Open, x, Sp, Plus, Sp, F.Id("i"), Close,
            Call("pc", q));
        return Disp(All("p", Poly(Real), All("D", Real,
            Seq(Call("natDegree", p), Sp, Le, Sp, d,
                Sp, Rightarrow, Sp, Open, Call("H", p), Sp, Iff, Sp, Call("U", e), Close))));
    }
}
