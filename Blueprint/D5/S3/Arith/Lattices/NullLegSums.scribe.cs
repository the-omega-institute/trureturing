using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices;

internal sealed class NullLegSumsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/Lattices/NullLegSums.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer displacement with one time component and finitely many space components need not be a sum of "
            + "integer null vectors that point to the future, even when its interval and parity allow it. Pairing with a "
            + "vector of interval at least 2 and odd support gives an obstruction. Pairing with a null vector gives a "
            + "sufficient condition on the interval, which is also necessary when the pairing is 2 and all components of "
            + "the null vector are odd.",
        H("Sums of Integer Null Legs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("null-leg-sums-odd-support"),
                DeclarationHandle.Create(Module + "not_laid_of_odd_support"),
                H("Interval at least two and odd support"),
                StatementSource.FromAuthor(OddSupportFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here I is a finite index set. A displacement v has an integer time component v_0 and integer "
                        + "space components v_i for i in I. The pairing is ⟨v,w⟩ = v_0 w_0 - Σ v_i w_i, and the interval "
                        + "is Q(v) = ⟨v,v⟩. A null leg is a displacement n with n_0 > 0 and Q(n) = 0. Laid(v) means that "
                        + "v is the sum of a finite list of null legs with at least one member; repetitions are "
                        + "allowed.")),
                    Paragraph(Text(
                        "Let S be the set of indices with c_i ≠ 0, let s be the sum of the squares n_i² over S, and "
                        + "write Q for Q(c). The Cauchy–Schwarz inequality on S gives "
                        + "(c_0 n_0 - ⟨c,n⟩)² ≤ (c_0² - Q) s, and s ≤ n_0². Hence ⟨c,n⟩ ≥ 1. Suppose that ⟨c,n⟩ = 1. Since "
                        + "c_0 and the c_i with i in S are odd, n_0² - s has the parity of ⟨c,n⟩, so it is odd and "
                        + "s ≤ n_0² - 1. The inequality then becomes (c_0 - n_0)² + (Q - 1)(n_0² - 1) ≤ 0. As Q ≥ 2, this "
                        + "forces c_0 = n_0 = 1 and contradicts c_0² ≥ Q.")),
                    Paragraph(Text(
                        "A sum of two or more null legs therefore has pairing at least 4 with c, and a single null leg "
                        + "has interval 0. In particular c itself is not a sum of null legs if Q(c) is 2 or 3, because "
                        + "⟨c,c⟩ = Q(c). For example, for every d ≥ 7 the displacement with time component 3, seven space "
                        + "components 1 and d - 7 space components 0 has interval 9 - 7 = 2, so it is not a sum of null "
                        + "legs.")),
                    Paragraph(Text(
                        "The conditions on c cannot be weakened. The displacement c = (3; 1, 1, 1, 1, 1, 1, 1, 1, 0) has "
                        + "interval 1 and pairing 1 with the null leg (3; 1, 1, 1, 1, 1, 1, 1, 1, 1). The displacement "
                        + "(2; 1, 1) has interval 2 and even time component, and its pairing with (1; 1, 0) is 1. The "
                        + "displacement (3; 2, 1, 1, 1) has interval 2 and a nonzero even space component, and its pairing "
                        + "with (2; 1, 1, 1, 1) is 1. With c_0 = -3 and seven space components 1 the pairing with "
                        + "(1; 1, 0, 0, 0, 0, 0, 0) is -4. Both constants of the conclusion are best possible. For "
                        + "c = (3; 1, 1, 1, 1, 1, 1, 1) the null legs (1; 1, 0, 0, 0, 0, 0, 0) and (1; 0, 1, 0, 0, 0, 0, 0) have "
                        + "pairing 2 with c, and their sum has pairing 4 and interval 2.")),
                    Paragraph(Text(
                        "For c = (3; 1, 1, 1, 1, 1, 1, 1) the lower bound is a known property of the anticanonical class "
                        + "of the plane blown up in seven points. Artebani and Pérez Garbayo (arXiv:2403.09945, proof of "
                        + "Proposition 1.2) derive it for nef classes from the genus formula and the Hodge index theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("null-leg-sums-divisible-interval"),
                DeclarationHandle.Create(Module + "laid_of_two_mul_pair_dvd_interval"),
                H("A sufficient condition on the interval"),
                StatementSource.FromAuthor(DivisibleFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The index set I is finite, and no parity of w is assumed. Write Q(v) = 2a⟨v,w⟩. Then a ≥ 0, and "
                        + "n = v - a w satisfies Q(n) = Q(v) - 2a⟨v,w⟩ = 0 and ⟨n,w⟩ = ⟨v,w⟩ > 0. If n_0 were at most 0, the "
                        + "Cauchy–Schwarz inequality would give ⟨n,w⟩ ≤ 0. So n is a null leg, and v is the sum of n and a "
                        + "copies of w.")),
                    Paragraph(Text(
                        "The sign conditions are needed. For w = (1; 1) the displacement (0; 0) has pairing 0 and interval 0, "
                        + "and (0; -2) has pairing 2 and interval -4. Neither is a sum of null legs, because "
                        + "the time component of such a sum is positive."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("null-leg-sums-odd-null-vector"),
                DeclarationHandle.Create(Module + "laid_iff_four_dvd_interval"),
                H("Pairing two with an odd null leg"),
                StatementSource.FromAuthor(OddNullFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The index set I is finite. Let n be a null leg. Because all components of w are odd, ⟨n,w⟩ has "
                        + "the parity of Q(n) = 0, and the Cauchy–Schwarz inequality gives ⟨n,w⟩ ≥ 0. If ⟨n,w⟩ = 0, "
                        + "then the sum of the squares (w_0 n_i - n_0 w_i)² vanishes, so w_0 n = n_0 w. Pairing with v gives "
                        + "w_0⟨v,n⟩ = 2n_0. As w_0 is odd, ⟨v,n⟩ is an even number 2a, and n = a w with a > 0.")),
                    Paragraph(Text(
                        "Let v be a sum of null legs. Their pairings with w are even, nonnegative and add up to 2. So one "
                        + "leg n has pairing 2 and every other leg is a positive integer multiple of w. Hence v = n + a w with "
                        + "an integer a ≥ 0, and Q(v) = 2a⟨n,w⟩ = 4a.")),
                    Paragraph(Text(
                        "The converse is the preceding theorem with ⟨v,w⟩ = 2.")),
                    Paragraph(Text(
                        "The parity of the components of w matters. With w = (2; 1, 1, 1, 1) the displacement "
                        + "(2; 1, 1, 0, 0) has pairing 2 and interval 2 and is the sum of (1; 1, 0, 0, 0) and "
                        + "(1; 0, 1, 0, 0).")),
                    Paragraph(Text(
                        "A vector with all components odd is a characteristic vector of the odd unimodular lattice: its "
                        + "pairing with any v has the parity of Q(v). The norm of a characteristic vector is congruent to "
                        + "the signature modulo 8 (van der Blij's lemma; see Borcherds, arXiv:math/9911195, section 0.1), so "
                        + "an odd null leg exists only if the number of space components is congruent to 1 modulo 8."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("null-leg-sums-attained-intervals"),
                DeclarationHandle.Create(Module + "exists_not_laid_interval"),
                H("All intervals congruent to two modulo four"),
                StatementSource.FromAuthor(AttainedFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write d = 8m + 1 with m ≥ 1 and q = 4k - 2 with k ≥ 1. The displacement "
                        + "w = (2m + 1; 2m - 1, 1, ..., 1) is a null leg with odd components, because "
                        + "(2m + 1)² - (2m - 1)² = 8m. Let f and g be the unit vectors of two space directions in which w "
                        + "has component 1, and put v = k w - f - g. Then v_0 = k(2m + 1) > 0, ⟨v,w⟩ = 2 and "
                        + "Q(v) = 4k - 2 = q. Since q is not divisible by 4, the preceding criterion shows that v is not a sum "
                        + "of null legs.")),
                    Paragraph(Text(
                        "The interval is preserved by every integral Lorentz transformation. Displacements with different "
                        + "intervals are therefore inequivalent, and in each of these dimensions infinitely many classes "
                        + "of future-pointing displacements with positive even interval are not sums of null legs."))),
                DescribeRole.Theorem))));

    private static readonly Formula I = F.Id("I");
    private static readonly Formula c = F.Id("c");
    private static readonly Formula d = F.Id("d");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula q = F.Id("q");
    private static readonly Formula v = F.Id("v");
    private static readonly Formula w = F.Id("w");

    private static Formula Integers() => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Sub(Formula symbol, Formula index) => Seq(symbol, Underscore, Grp(index));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Word(params Formula[] words) => Seq(F.Text, Grp([Sp, .. words, Sp]));

    private static Formula Pair(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, right, Rangle);

    private static Formula Interval(Formula value) => Seq(F.Id("Q"), Open, value, Close);

    private static Formula Laid(Formula value) => Seq(Name("Laid"), Open, value, Close);

    private static Formula Space(Formula index) => Seq(Integers(), Sp, Times, Sp, Integers(), Caret, Grp(index));

    private static Formula NullLeg() => Word(F.Id("null"), Sp, F.Id("leg"));

    private static Formula Odd() => Word(F.Id("odd"));

    private static Formula OddSupportFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, c, InMacro, Sp, Space(I), Colon, Sp,
            Sub(c, D(0)), Gt, D(0), Sp, Land, Sp, Interval(c), Ge, Sp, D(2), Sp, Land, Sp,
            Sub(c, D(0)), Odd(), Sp, Land, Sp,
            Open, Forall, Sp, i, InMacro, Sp, I, Comma, Sp, Sub(c, i), Odd(), Sp, Lor, Sp, Sub(c, i), Eq, D(0), Close),
        Seq(Implies, Sp, Open, Forall, Sp, n, NullLeg(), Comma, Sp, Pair(c, n), Ge, Sp, D(2), Close),
        Seq(Land, Sp, Open, Forall, Sp, v, Comma, Sp, Pair(c, v), Le, Sp, D(3), Sp, Land, Sp,
            Interval(v), Neq, Sp, D(0), Sp, Implies, Sp, Neg, Sp, Laid(v), Close),
    ]));

    private static Formula DivisibleFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, w, Comma, v, InMacro, Sp, Space(I), Colon, Sp,
            w, NullLeg(), Sp, Land, Sp, Pair(v, w), Gt, D(0), Sp, Land, Sp, Interval(v), Ge, Sp, D(0), Sp, Land, Sp,
            D(2), Pair(v, w), Mid, Sp, Interval(v)),
        Seq(Implies, Sp, Laid(v)),
    ]));

    private static Formula OddNullFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, w, Comma, v, InMacro, Sp, Space(I), Colon, Sp,
            w, NullLeg(), Sp, Land, Sp, Sub(w, D(0)), Odd(), Sp, Land, Sp,
            Open, Forall, Sp, i, InMacro, Sp, I, Comma, Sp, Sub(w, i), Odd(), Close, Sp, Land, Sp,
            Pair(v, w), Eq, D(2)),
        Seq(Implies, Sp, Open, Laid(v), Sp, Iff, Sp, D(0), Le, Sp, Interval(v), Sp, Land, Sp,
            D(4), Mid, Sp, Interval(v), Close),
    ]));

    private static Formula AttainedFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, d, Ge, Sp, D(9), Comma, Sp, d, Equiv, Sp, D(1), Pmod, Grp(D(8)), Comma, Sp,
            Forall, Sp, q, Gt, D(0), Comma, Sp, q, Equiv, Sp, D(2), Pmod, Grp(D(4)), Comma),
        Seq(Exists, Sp, v, InMacro, Sp, Space(d), Comma, Sp, Sub(v, D(0)), Gt, D(0), Sp, Land, Sp,
            Interval(v), Eq, q, Sp, Land, Sp, Neg, Sp, Laid(v)),
    ]));
}
