using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class FractionCommutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/FractionCommutation.";
    private static readonly LibraryNoteRef Conway =
        LibraryNoteRef.Create("D5/L/Computability/conway1987fractran");

    private static readonly Formula
        p = F.Id("p"), u = F.Id("u"), v = F.Id("v");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two different fractions in lowest terms act on the natural numbers by commuting maps exactly when neither denominator shares a prime with the other fraction.",
        H("Commuting Fractions in FRACTRAN"),
        Blocks(
            Paragraph(Text("Conway's language FRACTRAN runs a list of positive fractions on a natural number: "
                + "multiply the number by the first fraction that gives an integer. A program with one "
                + "fraction A/D sends n to nA/D when D divides n, and leaves n unchanged otherwise. For a "
                + "fraction in lowest terms, D divides n exactly when nA/D is an integer. The map advance "
                + "below is this one step.")),
            Paragraph(Text("Reading a positive number as its vector of prime exponents turns a fraction in lowest "
                + "terms into a guarded rule. The denominator is the guard and the numerator is what is "
                + "added. Whether two fractions commute is therefore a question about shared primes.")),
            Theorem("one-fraction-programs-commute", "advance_commute_iff", "Two fractions commute when three pairs are coprime",
                Rows(
                    Seq(Given(Typed(Op("Fraction"), u, v)), Sp,
                        Coprime(Num(u), Den(u)), Sp, Rightarrow, Sp, Coprime(Num(v), Den(v)), Sp, Rightarrow),
                    Indent(Open, Seq(Step(u), Sp, Circ, Sp, Step(v), Eq, Step(v), Sp, Circ, Sp, Step(u)), Sp, Leftrightarrow,
                        Sp, u, Eq, v, Sp, Lor),
                    Indent(Indent(Paren(Join(Land, Coprime(Den(u), Den(v)), Coprime(Num(u), Den(v)),
                        Coprime(Num(v), Den(u)))), Close)),
                    Indent(Land, Sp, Open, u, Neq, Sp, v, Sp, Rightarrow, Sp, Forall, Sp, p, Sp, InMacro, Sp, N,
                        Comma, SemiSpace, Fn("Prime", p), Sp, Rightarrow),
                    Indent(Indent(p, Sp, Mid, Sp, Join(Cdot, Gcd2(Den(u), Den(v)), Gcd2(Num(u), Den(v)),
                        Gcd2(Num(v), Den(u))), Sp, Rightarrow)),
                    Indent(Indent(At(Step(u), At(Step(v), Start)), Sp, Neq, Sp,
                        At(Step(v), At(Step(u), Start)), Close))), AssessedProvenance.FromRepo(Conway),
                "The two fractions are a_u/d_u and a_v/d_v, with positive numerators and denominators, "
                + "both in lowest terms. For different fractions the maps commute exactly when the "
                + "denominators share no prime and neither numerator shares a prime with the denominator of "
                + "the other fraction. The numerators may share primes.",
                "If a prime p divides one of the three greatest common divisors, the number d_u d_v / p "
                + "already tells the two orders apart. For 1/2 and 1/4 the prime is 2 and the number is 4: "
                + "applying 1/2 first gives 2, which 1/4 leaves unchanged, while applying 1/4 first gives "
                + "1. The fractions have to be in lowest terms: written as 2/2, the number one leaves every "
                + "n unchanged and commutes with 1/2, although both denominators are even. These two "
                + "examples were checked by hand and are not compiled in Lean.",
                "The number zero is a fixed point of both maps. On positive numbers, multiplication by a "
                + "fraction becomes a guarded rule on prime exponents, whose conflict set consists of the "
                + "primes dividing the three greatest common divisors.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Step(Formula fraction) => Sub(Op("advance"), fraction);

    private static Formula Coprime(Formula left, Formula right) => Fn("Coprime", left, right);

    private static Formula Gcd2(Formula left, Formula right) => Seq(Gcd, Paren(Seq(left, Comma, Sp, right)));

    private static Formula Start => new Formula.Fraction(Seq(Den(u), Sp, Cdot, Sp, Den(v)), p);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Num(Formula rule) => Sub(F.Id("a"), rule);

    private static Formula Den(Formula rule) => Sub(F.Id("d"), rule);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula Join(Formula connective, params Formula[] parts) =>
        parts.Aggregate((left, right) => Seq(left, Sp, connective, Sp, right));

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Given(params Formula[] binders) => Seq(Forall, Sp, Seq(binders), Comma);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
