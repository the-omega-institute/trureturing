using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class PolarDerivativeHalfPlaneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A polar root enclosure gives a direct polynomial real-zero criterion.",
        H("Polar Derivatives and Closed Half-Plane Root Enclosures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polar-derivative"),
                DeclarationHandle.Create(Prefix + "polarCompanion"),
                H("A polar expression with a real companion"),
                StatementSource.FromAuthor(PolarFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real polynomials p and q, write pc for coefficientwise complexification. "
                    + "The polynomial E is pc(p) minus (X+i)pc(q). "
                    + "For p of degree n greater than zero, q=p'/n gives the normalized "
                    + "classical polar derivative at -i. Arbitrary real multiples of p' "
                    + "are also allowed as companions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("polar-half-plane-hyperbolic"),
                DeclarationHandle.Create(Prefix + "polar_companion_hyperbolic"),
                H("The closed half-plane criterion"),
                StatementSource.FromAuthor(CriterionFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Hyperbolic means that every complex zero of pc has zero imaginary part. "
                        + "The premise quantifies over all evaluation zeros of E, so it also "
                        + "excludes E being identically zero. There is no degree restriction, "
                        + "no simplicity assumption, and the real companion q is arbitrary.")),
                    Paragraph(Text(
                        "For z in the open upper half-plane and a root w of E in the closed "
                        + "upper half-plane, the squared distance from conjugate(z) to w minus "
                        + "the squared distance from z to w is 4 Im(z) Im(w). Factorization "
                        + "with multiplicity therefore gives abs(E(z)) at most abs(E(conjugate(z))). "
                        + "The latter value is nonzero. Meanwhile abs(1+iz) is strictly less "
                        + "than abs(1-iz). The identity "
                        + "2pc(z)=(1+iz)E(z)+(1-iz)conjugate(E(conjugate(z))) "
                        + "then excludes an upper-half-plane zero of pc. Real coefficients "
                        + "exclude a lower-half-plane zero by conjugation. Roots of E on "
                        + "the real boundary and repeated roots remain in scope.")),
                    Paragraph(Text(
                        "This applies to every native Jensen polynomial J(gamma,d,n), "
                        + "including shift zero, by taking p to be that real polynomial. "
                        + "Choosing q to be a real multiple of its derivative gives the "
                        + "polar differential criterion. The argument is an elementary "
                        + "polynomial Hermite-Biehler mechanism. The non-strict version of "
                        + "that theorem is stated by Borcea and Branden in Polya-Schur master "
                        + "theorems for circular domains and their boundaries, section 3.1, "
                        + "Theorem 9 (https://annals.math.princeton.edu/2009/170-1/p14). "
                        + "No enclosure for the actual theta source, no explicit cosine secant "
                        + "classification, and no de Bruijn-Newman bound is asserted here."))),
                DescribeRole.Theorem))));

    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula RealPolynomial => Seq(Real, OpenBracket, F.Id("X"), CloseBracket);
    private static Formula Call(string name, params Formula[] args) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, Join(args), Close);
    private static Formula Join(Formula[] args)
    {
        var result = args[0];
        for (var i = 1; i < args.Length; i++) result = Seq(result, Comma, Sp, args[i]);
        return result;
    }
    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, domain, Comma, Sp, body);
    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);

    private static Formula PolarFormula()
    {
        var p = F.Id("p"); var q = F.Id("q");
        return Disp(All("p", RealPolynomial, All("q", RealPolynomial,
            Equal(Call("E", p, q), Seq(Call("pc", p), Sp, Minus, Sp,
                Open, F.Id("X"), Sp, Plus, Sp, F.Id("i"), Close, Call("pc", q))))));
    }

    private static Formula CriterionFormula()
    {
        var p = F.Id("p"); var q = F.Id("q"); var z = F.Id("z");
        var enclosure = All("z", Complex,
            Seq(Equal(Call("eval", Call("E", p, q), z), D(0)), Sp, Rightarrow, Sp,
                D(0), Sp, Le, Sp, Call("Im", z)));
        return Disp(All("p", RealPolynomial, All("q", RealPolynomial,
            Seq(Open, enclosure, Close, Sp, Rightarrow, Sp, Call("Hyperbolic", p)))));
    }
}
