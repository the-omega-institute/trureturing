using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class GaussianArgumentIndependenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PrimeForms/conwayradinsadun1998angles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The arguments of Gaussian integers, divided by π and taken together with 1, are linearly independent over the "
            + "rational numbers exactly when no product of powers of the integers and their conjugates has an integral "
            + "fourth power. For Gaussian primes only the norms matter.",
        H("Arguments of Gaussian Integers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gaussian-argument-independence-criterion"),
                DeclarationHandle.Create(Module + "linearIndependent_arg_div_pi_iff"),
                H("Independence and fourth powers"),
                StatementSource.FromAuthor(CriterionFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Here arg is the argument in the interval (-π, π], and another choice of the argument changes "
                        + "nothing, because it adds an even integer to arg(z)/π. The index set I is arbitrary. The "
                        + "exponent vector e has finite support, so the product is finite; for finite I this is no "
                        + "restriction. Linear independence refers to the family formed by the number 1 and the "
                        + "numbers arg(z_j)/π, so a repeated value makes it dependent. With the convention arg 0 = 0 no "
                        + "z_j has to be nonzero: if some z_j is zero, both sides are false.")),
                    Paragraph(Text(
                        "The main step concerns one nonzero Gaussian integer w = a + bi: its argument is a rational "
                        + "multiple of π if and only if w⁴ is a rational integer. The number "
                        + "cos(2 arg w) = (a² - b²)/(a² + b²) is rational. If arg w is a rational multiple of π, Niven's "
                        + "theorem leaves only the values 0, ±1/2 and ±1. The values ±1/2 would give a² = 3b² or "
                        + "b² = 3a², which is impossible for integers that are not both zero. In the other cases "
                        + "ab(a² - b²) = 0, and the imaginary part of w⁴ is 4ab(a² - b²). Conversely, if w⁴ is real, then "
                        + "sin(4 arg w) = 0.")),
                    Paragraph(Text(
                        "Arguments add modulo 2π, so the argument of the product W attached to e differs from the sum "
                        + "of the numbers e_j arg(z_j) by an integral multiple of 2π. A linear relation over the "
                        + "rational numbers, after multiplication by a common denominator, says that such a sum is a rational "
                        + "multiple of π for some e ≠ 0. By the main step this means that W⁴ is a rational integer.")),
                    Paragraph(Text(
                        "Conway, Radin and Sadun (arXiv:math-ph/9812019, section 2) use the additivity of arguments and "
                        + "the fact that a product with argument in πZ is real; they do not state this criterion for "
                        + "arbitrary Gaussian integers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gaussian-argument-independence-primes"),
                DeclarationHandle.Create(Module + "linearIndependent_arg_prime_div_pi_iff"),
                H("Gaussian primes"),
                StatementSource.FromAuthor(PrimeFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "N(a + bi) = a² + b² is the norm. The index set I is again arbitrary. In particular, one Gaussian "
                        + "prime over each rational prime p ≡ 1 (mod 4) gives an infinite independent family.")),
                    Paragraph(Text(
                        "Suppose that the norms are distinct primes congruent to 1 modulo 4 and that W⁴ is a rational "
                        + "integer for some e ≠ 0. Replacing e by -e replaces W by its conjugate, so some e_j may be taken "
                        + "positive. Then q_j divides W, hence W⁴, which equals the fourth power of the conjugate of W. "
                        + "So q_j divides one of the factors of that conjugate. Comparison of norms shows that this factor "
                        + "is the conjugate of q_j. A Gaussian integer a + bi that divides its conjugate has the same fourth power as "
                        + "its conjugate, so ab(a² - b²) = 0, and its norm is a square or even. This contradicts the "
                        + "choice of the norm. A Gaussian integer of prime norm is prime, so primality need not be checked "
                        + "for this direction.")),
                    Paragraph(Text(
                        "Conversely, each excluded case gives a relation. The norm of a Gaussian prime is a prime p or the "
                        + "square p². If it is p², then q⁴ = p⁴. If it is 2, then q⁴ = -4. An odd prime norm is a sum of "
                        + "two squares and hence congruent to 1 modulo 4. If two members q and r of the family have the same norm, "
                        + "then q divides r or the conjugate of r, and accordingly the fourth power of q times the conjugate "
                        + "of r, or of qr, is the fourth power of the norm.")),
                    Paragraph(Text(
                        "The argument from unique factorization is in section 2 of Conway, Radin and Sadun "
                        + "(arXiv:math-ph/9812019), who attribute the method to Størmer; they state the independence for "
                        + "one chosen Gaussian prime over each p ≡ 1 (mod 4) and do not state the converse for an arbitrary "
                        + "family of Gaussian primes."))),
                DescribeRole.Theorem))));

    private static readonly Formula I = F.Id("I");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula j = F.Id("j");
    private static readonly Formula z = F.Id("z");
    private static readonly Formula q = F.Id("q");
    private static readonly Formula e = F.Id("e");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula p = F.Id("p");

    private static Formula Set(string letter) => Seq(Mathbb, Grp(F.Id(letter)));

    private static Formula GaussianIntegers() => Seq(Set("Z"), OpenBracket, F.Id("i"), CloseBracket);

    private static Formula Sub(Formula symbol, Formula index) => Seq(symbol, Underscore, Grp(index));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Word(params Formula[] words) => Seq(F.Text, Grp([Sp, .. words, Sp]));

    private static Formula Norm(Formula index) => Seq(F.Id("N"), Open, Sub(q, index), Close);

    private static Formula Independent(Formula symbol) => Seq(
        Open, D(1), Comma, Sp, Open, Name("arg"), Open, Sub(symbol, j), Close, Slash, Pi, Close, Underscore,
        Grp(Seq(j, InMacro, Sp, I)), Close,
        Word(F.Id("linearly"), Sp, F.Id("independent"), Sp, F.Id("over")), Set("Q"));

    private static Formula PositivePart(Formula value) =>
        Seq(Name("max"), Open, value, Comma, D(0), Close);

    private static Formula CriterionFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, z, Colon, I, To, Sp, GaussianIntegers(), Colon),
        Seq(Independent(z), Sp, Iff),
        Seq(Neg, Sp, Exists, Sp, e, Colon, I, To, Sp, Set("Z"),
            Word(F.Id("of"), Sp, F.Id("finite"), Sp, F.Id("support")), Comma, Sp, e, Sp, Neq, Sp, D(0), Sp, Land, Sp,
            Exists, Sp, n, InMacro, Sp, Set("Z"), Comma, Sp,
            Open, Prod, Underscore, Grp(Seq(j, InMacro, Sp, I)), Sp,
            Sub(z, j), Caret, Grp(PositivePart(Sub(e, j))), Cdot, Sp,
            Overline, Grp(Sub(z, j)), Caret, Grp(PositivePart(Seq(Minus, Sub(e, j)))), Close,
            Caret, Grp(D(4)), Eq, n),
    ]));

    private static Formula PrimeFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, q, Colon, I, To, Sp, GaussianIntegers(), Comma, Sp,
            Open, Forall, Sp, j, InMacro, Sp, I, Comma, Sp, Sub(q, j), Word(F.Id("prime")), Close, Sp, Implies),
        Seq(Open, Independent(q), Sp, Iff),
        Seq(Open, Forall, Sp, j, InMacro, Sp, I, Comma, Sp, Exists, Sp, p, Word(F.Id("prime")), Comma, Sp,
            p, Equiv, Sp, D(1), Pmod, Grp(D(4)), Sp, Land, Sp, Norm(j), Eq, p, Close),
        Seq(Land, Sp, Open, Forall, Sp, i, Comma, j, InMacro, Sp, I, Comma, Sp,
            i, Sp, Neq, Sp, j, Sp, Implies, Sp, Norm(i), Sp, Neq, Sp, Norm(j), Close, Close),
    ]));
}
