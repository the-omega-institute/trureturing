using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.ArithmeticalCongruence;

internal sealed class GrowthRatesDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/chapman2024plengths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of prime divisors determines maximum support growth, and singular local and global monoids have different minimum-length rates.",
        H("Three Factorization Growth Rates in Singular Arithmetical Congruence Monoids"),
        Blocks(
            Paragraph(Text(
                "Question 3.8 in Chapman, Dugan, Gaskari, Lycan, Mendoza De La Cruz, O’Neill, "
                + "and Ponomarenko, arXiv:2411.17010v1, printed p. 11, asks for the growth of "
                + "maximum support, minimum ordinary length, and minimum largest multiplicity along "
                + "the positive integer powers of a fixed nonunit in a singular arithmetical "
                + "congruence monoid. The citation uses the preprint’s wording and numbering.")),
            Definition("IsFactorization", "is-factorization", "Factorizations in the original monoid",
                "A factorization of y is a finite multiset of atoms of M(a,b) whose product is y. "
                + "An atom is a natural u > 1 congruent to a modulo b that admits no splitting into "
                + "two such nonunits. Group equal multiset entries by their counts to obtain the paper’s "
                + "factorization coordinates. Conversely, expand each positive coordinate into that many "
                + "copies of its atom. The ordering of the distinct atoms has no effect on the three lengths."),
            Definition("supportLength", "support-length", "Support length",
                "Count the distinct atoms in the multiset. This is the paper’s 0-length, which "
                + "counts coordinates of positive multiplicity."),
            Definition("ordinaryLength", "ordinary-length", "Ordinary length",
                "Count all the entries of the multiset with multiplicity. This is the paper’s 1-length."),
            Definition("maxMultiplicity", "maximum-multiplicity", "Largest multiplicity",
                "Take the maximum number of copies of any atom in the multiset. This is the paper’s ∞-length."),
            Definition("maxSupport", "maximum-support", "Maximum support over factorizations",
                "Write L₀(y) for the maximum support length among all factorizations of y."),
            Definition("minLength", "minimum-length", "Minimum ordinary length over factorizations",
                "Write m₁(y) for the minimum ordinary length among all factorizations of y."),
            Definition("minMaxMultiplicity", "minimum-maximum-multiplicity",
                "Minimum largest multiplicity over factorizations",
                "Write m∞(y) for the minimum largest multiplicity among all factorizations of y. "
                + "All three extrema are attained for every nonunit. Induction on y gives an atomic "
                + "factorization by splitting each reducible nonunit into smaller nonunits. The total "
                + "prime multiplicity of y bounds the length of each factorization and hence its support "
                + "and largest multiplicity. The extrema can be attained by different factorizations."),
            Describe.Lean(
                DescribeId.Create("three-growth-rates"), DeclarationHandle.Create(Root + "three_growth_rates"),
                H("The three growth rates with their full bounds"),
                StatementSource.FromAuthor(RateBounds()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Fix positive a and b with a² ≡ a (mod b), d = gcd(a,b) > 1, and a nonunit x in "
                        + "M(a,b). Let r count the distinct primes of x and q the distinct primes of d. "
                        + "In the first row, Kₙ = L₀(xⁿ). Positive natural "
                        + "constants C₁, C₂ and N work simultaneously for every natural n ≥ N. "
                        + "Taking positive real r-th roots gives lower and upper amplitudes "
                        + "C₁ to the power −1/r and C₂ to the power 1/r multiplying n to the power "
                        + "(r − 1)/r. Thus the maximum support is Θ(n^((r − 1)/r)), "
                        + "including Θ(1) for r = 1.")),
                    Paragraph(Text(
                        "If q = 1, positive natural constants C and E work for every positive integer n. "
                        + "The exact inequalities are n ≤ C m∞(xⁿ), m∞(xⁿ) ≤ m₁(xⁿ), and m₁(xⁿ) ≤ En. "
                        + "Both minima therefore have order Θ(n) with lower amplitude 1/C and upper amplitude E.")),
                    Paragraph(Text(
                        "If q ≥ 2, a single positive natural C depending only on the monoid works "
                        + "for every nonunit y. The exact inequalities are 1 ≤ m∞(y) ≤ m₁(y) ≤ C. "
                        + "Every positive power of x is a nonunit, so both minima have order Θ(1) "
                        + "along those powers. The conditions d > 1 and d dividing x give 1 ≤ q ≤ r, "
                        + "and the complementary modulus b/d may be 1.")),
                    Paragraph(Text(
                        "For the support lower bound, factor the nonunit cofactor of a whole grid and "
                        + "include every grid atom in the resulting factorization. For the upper bound, "
                        + "choose a factorization attaining maximum support. The coordinate estimate counts "
                        + "its distinct atoms below the cutoff T, and each distinct heavier atom uses more "
                        + "than T of the shared prime multiplicity budget nΩ(x), where Ω counts rational "
                        + "prime factors with multiplicity. Choosing T at the scale n to the power 1/r "
                        + "gives the two support inequalities.")),
                    Paragraph(Text(
                        "When d has a single prime divisor p, atom_bounded_coordinate bounds vₚ(u) "
                        + "for every atom u by B = (φ(b/d) + 1)vₚ(d). Since vₚ(xⁿ) = nvₚ(x) ≥ n, "
                        + "each factorization has at least n/B atom occurrences. At the fixed cutoff "
                        + "H = 2BΩ(x), the total prime budget nΩ(x) allows at most n/(2B) occurrences "
                        + "with Ω(u) > H. By card_supported_atoms_le, the others fall in at most "
                        + "F = B(H + 1)^(r − 1) distinct types. In a factorization attaining the minimum "
                        + "largest multiplicity, some atom therefore occurs at least n/(2BF) times. "
                        + "Every atom consumes at least "
                        + "one unit of the required valuation, giving the upper bound on ordinary length. "
                        + "The proof takes C = 2BF and E = vₚ(x).")),
                    Paragraph(Text(
                        "For global monoids, an atom supported on the primes of d can absorb full periods "
                        + "of one required prime while staying an atom. If the seed atom fits with a reserve "
                        + "of d, absorb as many periods as possible and factor the remaining cofactor, whose "
                        + "valuation at the selected prime is bounded. If the seed with the reserve fails to "
                        + "divide y, a deficient required valuation already bounds the length. The two cases "
                        + "give a bound uniform in y. For seed u, shifted prime p and L = φ(b/d), "
                        + "the proof uses C = du + vₚ(d) + L + 1.")),
                    Paragraph(Text(
                        "Banister, Chaika, Chapman, and Meyerson (2007), Theorem 2.4(1) and its proof, "
                        + "give the local valuation bound k ≤ vₚ(u) ≤ k + t − 1 for each atom u, "
                        + "where d = pᵏ and t is the least positive exponent with pᵗ in the monoid. "
                        + "Summing those valuations gives linear minimum ordinary length. "
                        + "Their Theorem 2.3 and Baginski, Chapman, and Schaeffer (2008), Theorem 4.2, "
                        + "give a uniform bound on the shortest global factorization. The latter proof "
                        + "uses the amenable atom construction. That uniform bound yields constant "
                        + "order for both global minima.")),
                    Paragraph(Text(
                        "In the question’s own paper, Example 3.3 gives bounded minima in M(6,6), "
                        + "Theorem 3.5 gives linear minima on the specified support in M(4,6), and "
                        + "Propositions 3.6 and 3.7 give support exponents 1/2 for 28 and 40 and 2/3 "
                        + "for 70 in M(4,6). The general support exponent and the local bound on minimum "
                        + "largest multiplicity extend those checked results. The conclusion answers the "
                        + "question at the growth-order scale of §3. Priority beyond the cited sources "
                        + "and the wording of the version of record remain unverified."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string id, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Root + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula RateBounds()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var x = Seq(F.Id("x"), Caret, Grp(n));
        var y = F.Id("y");
        var support = Seq(F.Id("K"), Underscore, Grp(n), Caret, Grp(r));
        var scale = Seq(n, Caret, Grp(r, Minus, D(1)));
        var c = F.Id("C");
        var q = F.Id("q");
        var mOne = Seq(F.Id("m"), Underscore, Grp(D(1)));
        var mInf = Seq(F.Id("m"), Underscore, Grp(Infty));
        return Disp(new Formula.Aligned([
            Seq(scale, Sp, Le, Sp, c, Underscore, Grp(D(1)), support,
                Sp, Land, Sp, support, Sp, Le, Sp, c, Underscore, Grp(D(2)), scale,
                Quad, Sp, n, Sp, Ge, Sp, F.Id("N")),
            Seq(n, Sp, Le, Sp, c, At(mInf, x), Sp, Land, Sp,
                At(mInf, x), Sp, Le, Sp, At(mOne, x), Sp, Land, Sp,
                At(mOne, x), Sp, Le, Sp, F.Id("E"), n, Quad, Sp, q, Eq, D(1), Comma, Sp, n, Gt, D(0)),
            Seq(D(1), Sp, Le, Sp, At(mInf, y), Sp, Le, Sp, At(mOne, y), Sp, Le, Sp, c,
                Quad, Sp, q, Sp, Ge, Sp, D(2))
        ]));
    }

    private static Formula At(Formula function, Formula argument) => Seq(function, Open, argument, Close);
}
