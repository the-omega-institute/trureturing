using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Chebyshev;

internal sealed class ShiftedBernsteinCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.";
    private static readonly LibraryNoteRef AlQudahAlMheidat =
        LibraryNoteRef.Create("D5/L/Analysis/alqudahalmheidat2016changeofbasis");
    private static readonly LibraryNoteRef GoyalSigman =
        LibraryNoteRef.Create("D5/L/Analysis/goyalsigman2012bernstein");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Bernstein coefficients of the shifted Chebyshev polynomial are signed quotients of binomial coefficients, "
        + "largest in modulus at the middle index.",
        H("Bernstein coefficients of the shifted Chebyshev polynomial"),
        Blocks(
            Theorem("shifted-chebyshev-expansion", "chebyshev_comp_two_mul_X_sub_one", "The expansion over the integers",
                ExpansionFormula(), AssessedProvenance.FromLiterature(AlQudahAlMheidat),
                "Here T(n) is the Chebyshev polynomial of the first kind of index n, comp(P, Q) is the polynomial P(Q(X)), "
                + "choose is the binomial coefficient, and the equality holds in the ring of integer polynomials. Applying the "
                + "ring map from the integers gives the same identity over every commutative ring.",
                "It suffices to compare the values at every complex number p. Choose complex a and b with a² = p and b² = p - 1, "
                + "and put u = (a + b)² and v = (a - b)². Then u v = (a² - b²)² = 1 and u + v = 2(2p - 1). "
                + "By a known identity for power sums of two inverse numbers, uⁿ + vⁿ = 2 T(n)((u + v)/2), which is 2 T(n)(2p - 1). On the other hand, "
                + "uⁿ + vⁿ = (a + b)²ⁿ + (a - b)²ⁿ. In the two binomial expansions the terms with an odd power of b cancel "
                + "and the others are doubled. Since b² = -(1 - p), the term with index 2k contributes the sign (-1)ⁿ⁻ᵏ. "
                + "AlQudah and AlMheidat print the same signs and ratios of coefficients, with the argument written x on the interval from 0 to 1 "
                + "and with a repeated scalar factor. The Library note gives the details."),
            Theorem("shifted-chebyshev-bernstein-coefficients", "chebyshev_eq_sum_bernstein_iff", "The Bernstein coefficients",
                CoefficientFormula(), AssessedProvenance.FromLiterature(AlQudahAlMheidat),
                "The polynomial bernstein(n, k) is choose(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ with real coefficients. "
                + "The theorem says that the displayed numbers are coefficients of T(n)(2X - 1) in this basis, and that no other numbers are.",
                "Divide the coefficient of Xᵏ (1 - X)ⁿ⁻ᵏ in the integer expansion by the nonzero number choose(n, k). "
                + "Uniqueness is the linear independence of the Bernstein polynomials of a fixed degree."),
            Theorem("shifted-chebyshev-largest-modulus", "bernstein_modulus_ratio_and_max", "Ratios and the largest modulus",
                ModulusFormula(), AssessedProvenance.FromRepo(AlQudahAlMheidat),
                "The quotients are rational numbers, and the floors are integer parts of n/2 and (n + 1)/2. The two indices agree when "
                + "n is even and are the two middle indices when n is odd. The indices k run through the natural numbers.",
                "Multiplying the usual relations between neighbouring binomial coefficients gives the ratio (2n - 2k - 1)/(2k + 1). "
                + "It exceeds 1 as long as 2k + 2 ≤ n, so the moduli increase strictly up to the index ⌊n/2⌋. "
                + "The modulus at k equals the modulus at n - k, which settles the indices above ⌊n/2⌋: "
                + "n - k = ⌊n/2⌋ means k = ⌊(n + 1)/2⌋. The ratio is also recorded as Eq. (1.6) of AlQudah and AlMheidat. "
                + "The position of the maximum is an elementary consequence, and no novelty is claimed."),
            Theorem("bernstein-coefficients-and-bits", "exists_mean_of_bits_iff", "Means of functions of independent bits",
                MeanFormula(), AssessedProvenance.FromRepo(GoyalSigman),
                "The set S is any infinite set of real numbers, and P(p) is the value of P at p. The function s assigns a real number to each word of N bits. "
                + "The bits are independent and each is true with probability p, "
                + "so weight(p, b) is p for b = true and 1 - p for b = false, and the sum over the words is the mean of s. "
                + "The interval from 0 to 1 is one choice of S. For p outside it the sum is still defined by the same expression but is no longer a mean. "
                + "The coefficients a(k) are unique, so the right-hand side says that P has degree at most N and that all its "
                + "Bernstein coefficients of degree N lie in the interval.",
                "The probability of a word with k true bits is pᵏ (1 - p)ᴺ⁻ᵏ. There are choose(N, k) such words. Hence the mean of s is the "
                + "combination of the Bernstein polynomials whose coefficient at k is the average of s over the words with k true bits, "
                + "and an average of numbers in the interval lies in the interval. Agreement at infinitely many points gives "
                + "equality of polynomials. Conversely, let s take the value a(k) on every word with k true bits. "
                + "Infinity of S is needed: on a finite set, adding to P a multiple of the product of the factors X - x over the points x of the set changes no value there. "
                + "The abstract of Goyal and Sigman states that a Bernoulli variable of bias f(p) can be simulated from a number of samples "
                + "computable in advance if and only if f is a Bernstein polynomial with coefficients between 0 and 1. "
                + "Their full text was not consulted; the equivalence for N bits and an arbitrary interval is derived here, and no novelty is claimed."),
            Paragraph(Text(
                "Together these statements determine by hand how strongly a mean of N = n bits can follow T(n)(2p - 1). "
                + "For a real number c, some function of n bits with values between -1 and 1 has mean c T(n)(2p - 1) for all p "
                + "exactly when |c| times the largest modulus is at most 1. This combination is not a separate Lean theorem.")))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula,
        AssessedProvenance provenance, string notation, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance,
            Blocks(Paragraph(Text(notation)), Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(X(name), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Or, Par(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula In(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Interval(Formula a, Formula b) => Seq(OpenBracket, a, Comma, Sp, b, CloseBracket);

    private static Formula Twice(Formula a) => Seq(D(2), Sp, a);
    private static Formula Rest => Seq(X("n"), Minus, X("k"));
    private static Formula Next => Seq(X("k"), Plus, D(1));
    private static Formula UpTo(string top) => new Formula.Subscript(Sum, Seq(D(0), Le, Sp, X("k"), Le, Sp, X(top)));
    private static Formula Sign => Pow(Par(Seq(Minus, D(1))), Rest);
    private static Formula Shifted => Call("comp", App("T", X("n")), Seq(Twice(X("X")), Minus, D(1)));
    private static Formula Modulus(Formula index) =>
        new Formula.Fraction(Call("choose", Twice(X("n")), Twice(index)), Call("choose", X("n"), index));
    private static Formula Floor(Formula body) => Seq(Lfloor, Sp, body, Rfloor);
    private static Formula LowerMiddle => Floor(Seq(X("n"), Slash, D(2)));
    private static Formula UpperMiddle => Floor(Seq(Par(Seq(X("n"), Plus, D(1))), Slash, D(2)));
    private static Formula Combination(string degree) =>
        Seq(UpTo(degree), Sp, App("a", X("k")), Sp, Call("bernstein", X(degree), X("k")));
    private static Formula Coefficients(string degree) => new Formula.TypeArrow(Call("Fin", Seq(X(degree), Plus, D(1))), Real);

    private static Formula ExpansionFormula() => All("n", Nat, Equal(Shifted,
        Seq(UpTo("n"), Sp, Sign, Sp, Call("choose", Twice(X("n")), Twice(X("k"))), Sp,
            Pow(X("X"), X("k")), Sp, Pow(Par(Seq(D(1), Minus, X("X"))), Rest))));

    private static Formula CoefficientFormula() => All("n", Nat, All("a", Coefficients("n"), Iff(
        Equal(Shifted, Combination("n")),
        All("k", Call("Fin", Seq(X("n"), Plus, D(1))), Equal(App("a", X("k")), Seq(Sign, Sp, Modulus(X("k"))))))));

    private static Formula ModulusFormula() => All("n", Nat, And(
        All("k", Nat, Imp(Less(X("k"), X("n")), Equal(
            new Formula.Fraction(Modulus(Par(Next)), Modulus(X("k"))),
            new Formula.Fraction(Seq(Twice(X("n")), Minus, Twice(X("k")), Minus, D(1)), Seq(Twice(X("k")), Plus, D(1)))))),
        All("k", Nat, Imp(AtMost(X("k"), X("n")), And(
            AtMost(Modulus(X("k")), Modulus(LowerMiddle)),
            Iff(Equal(Modulus(X("k")), Modulus(LowerMiddle)),
                Or(Equal(X("k"), LowerMiddle), Equal(X("k"), UpperMiddle))))))));

    private static Formula MeanFormula()
    {
        var words = new Formula.TypeArrow(Call("Fin", X("N")), Seq(Operatorname, Grp(X("Bool"))));
        var mean = Seq(new Formula.Subscript(Sum, Seq(X("w"), Colon, words)), Sp, App("s", X("w")), Sp,
            new Formula.Subscript(Prod, Seq(X("i"), Colon, Call("Fin", X("N")))), Sp,
            Call("weight", X("p"), App("w", X("i"))));
        var range = Interval(F.Alpha, F.Beta);
        return All("N", Nat, Seq(Forall, Sp, F.Alpha, Comma, F.Beta, InMacro, Sp, Real, Comma, Sp,
            All("P", Seq(Real, OpenBracket, X("X"), CloseBracket), All("S", Call("Set", Real), Imp(Call("Infinite", X("S")), Iff(
                Some("s", new Formula.TypeArrow(Par(words), Real), And(
                    All("w", words, In(App("s", X("w")), range)),
                    All("p", X("S"), Equal(App("P", X("p")), mean)))),
                Some("a", Coefficients("N"), And(
                    All("k", Call("Fin", Seq(X("N"), Plus, D(1))), In(App("a", X("k")), range)),
                    Equal(X("P"), Combination("N"))))))))));
    }
}
