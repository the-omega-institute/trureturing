using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class OrthantLocalityValuesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.";
    private static readonly LibraryNoteRef CoveringTables =
        LibraryNoteRef.Create("D5/L/Hamming/keri2009coveringtables");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Robust covering codes give the exact orthant locality radius in nine dimensions, and pairs of holes suffice only for odd width or dimension 2, 3 or 5.",
        H("Orthant Locality Radius: Exact Values and When Pairs Suffice"),
        Blocks(
            Paragraph(Text(
                "Here r(n,d) is the least locality radius of OrthantLocality, P(n,d) = "
                    + "⌈(d+2)(n−1)/2⌉ + 1 is the pair bound, and δ_n(d) is the sign game of "
                    + "OrthantLocalityBounds: the max over A in {−1,1}^{d×d} of the min over odd "
                    + "integer vectors s with |s_k| ≤ n−1 of max_i (A s)_i. For even n the "
                    + "bounds of OrthantLocalityBounds bracket 2r(n,d) between "
                    + "(d+2)(n−1) + 2 + δ_n(d) and (d+2)(n−1) + 2 + max(δ_2(d), d−2n), and "
                    + "2r(2,d) = d + 4 + ε(d), where ε(d) is the punctured sign game defined "
                    + "there.")),
            Describe.Lean(
                DescribeId.Create("orthant-values-sign-bounds"),
                DeclarationHandle.Create(Prefix + "delta_bounds"),
                H("Bounds on the sign game in every dimension"),
                StatementSource.FromAuthor(SignBounds()),
                AssessedProvenance.FromRepo(CoveringTables),
                Blocks(
                    Paragraph(Text(
                        "Here C(d,i) is the binomial coefficient, and the sum of C(d,i) over "
                            + "i ≤ ρ is the volume V(d,ρ) of a Hamming ball of radius ρ, the "
                            + "number of words of length d and weight at most ρ.")),
                    Paragraph(Text(
                        "The lower bounds come from robust codes. Let M be a sign matrix with L "
                            + "columns and at most d rows such that max_i (M x)_i ≥ k for every "
                            + "odd integer vector x in ℤ^L, and let L ≤ d with L ≡ d (mod 2). "
                            + "Splitting the d coordinates into L groups of odd size, and "
                            + "repeating rows, gives δ_n(d) ≥ k for every n ≥ 2, because a sum "
                            + "of an odd number of odd integers is odd. Taking for M all 2^j "
                            + "sign vectors of length j gives max_i (M x)_i = Σ_m |x_m| ≥ j; for "
                            + "j = 0 the two constant rows (1, …, 1) and (−1, …, −1) suffice. A "
                            + "covering code of length 5 with 7 words and radius 1 gives k = 3, "
                            + "and a covering code of length 6 with 12 words and radius 1 gives "
                            + "k = 4; in both cases a finite case check shows that the code "
                            + "stays robust on all odd integer vectors, not only on {−1,1}^L. "
                            + "The covering property of these two codes is classical: 7 and 12 "
                            + "are the least sizes K(5,1) and K(6,1) of such codes.")),
                    Paragraph(Text(
                        "For the upper bounds, every sign vector is an odd integer vector with "
                            + "|s_k| ≤ n−1, so the min over the larger set is at most the min "
                            + "over {−1,1}^d, which gives δ_n(d) ≤ δ_2(d). The last bound is the "
                            + "classical sphere-covering bound: if d·V(d,ρ) < 2^d, "
                            + "the d balls of radius ρ around the rows miss some sign vector; it "
                            + "differs from every row in more than ρ coordinates, so every row "
                            + "sum is at most d − 2ρ − 2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-values-sign-game"),
                DeclarationHandle.Create(Prefix + "delta_values"),
                H("Values of the sign game"),
                StatementSource.FromAuthor(SignValues()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The values do not depend on n. In particular δ_n(d) = δ_2(d) for these "
                            + "d and every n ≥ 2, which is exactly what makes the bounds of "
                            + "OrthantLocalityBounds meet for even n. For d ≠ 8 the lower and "
                            + "upper bounds of the previous theorem coincide, with radii "
                            + "ρ = 0, 0, 0, 1, 1, 1, 2, 3 for d = 2, 3, 4, 5, 6, 7, 9, 12. At "
                            + "d = 8 the count gives only δ_2(8) ≤ 4, and "
                            + "EightWordPuncturedCover supplies δ_2(8) ≤ 2 and ε(8) ≤ 2. That "
                            + "kernel-checked search is needed only for the value at d = 8 here "
                            + "and in the next theorem. The bounds of the previous theorem, the "
                            + "classification of the dimensions in which pairs suffice and the "
                            + "excess theorem do not use it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-values-even-radius"),
                DeclarationHandle.Create(Prefix + "localityRadius_even_values"),
                H("Exact radii for every even width"),
                StatementSource.FromAuthor(EvenValues()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For even n ≥ 4 the term d − 2n is at most δ_2(d) in all nine "
                            + "dimensions, and the two bounds meet at (d+2)(n−1) + 2 + δ_n(d). "
                            + "For n = 2 and d ≤ 7 the same holds; for n = 2 and d = 8, 9, 12 the "
                            + "exact formula of width two with ε(8) = 2, ε(9) = 3, ε(12) = 4 "
                            + "gives r(2,8) = 7, r(2,9) = 8 and r(2,12) = 10, which fit the same "
                            + "rows. For d = 3 the row 2r(n,3) = 5n − 2 agrees with the "
                            + "radius 2n − 1 + ⌊n/2⌋ of WideOctantLocality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-values-pairs-suffice"),
                DeclarationHandle.Create(Prefix + "localityRadius_eq_pairBound_iff"),
                H("Pairs of holes give the radius exactly when n is odd or d is 2, 3 or 5"),
                StatementSource.FromAuthor(PairsSuffice()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For even n, 2P(n,d) equals (d+2)(n−1) + 2 + (d mod 2). The values "
                            + "δ_2(2) = 0, δ_2(3) = 1 and δ_2(5) = 1 equal d mod 2, and the upper "
                            + "bound then gives r(n,d) ≤ P(n,d). "
                            + "For even d ≥ 4 the four sign vectors of length 2 give δ_n(d) ≥ 2, and for "
                            + "odd d ≥ 7 the length-5 code gives δ_n(d) ≥ 3, so the radius "
                            + "exceeds the pair bound. For even n, dimension 5 is therefore the "
                            + "last dimension in which pairs of holes determine the radius."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-values-excess"),
                DeclarationHandle.Create(Prefix + "localityRadius_sub_pairBound"),
                H("The excess over the pair bound is unbounded"),
                StatementSource.FromAuthor(Excess()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Combine δ_n(d) ≥ j from the sign vectors of length j with the lower bound "
                            + "(d+2)(n−1) + 2 + δ_n(d) ≤ 2r(n,d) and the formula for 2P(n,d). "
                            + "For the second line, choose j = 2B when d is even and j = 2B + 1 "
                            + "when d is odd. For even d the first line gives the same conclusion "
                            + "already for 4^B ≤ d."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula ForAllNat(params Formula[] names) =>
        Seq(Forall, Sp, Seq(names), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp);
    private static Formula R(Formula n, Formula d) => new Formula.Apply(F.Id("r"), [n, d]);
    private static Formula P(Formula n, Formula d) => new Formula.Apply(F.Id("P"), [n, d]);
    private static Formula DeltaOf(Formula n, Formula d) => Seq(Sub(DeltaLower, n), Paren(d));
    private static Formula EvenHyp(Formula n) => Seq(
        n, Sp, Name("even"), Sp, Land, Sp, n, Sp, Ge, Sp, D(2), Sp, Rightarrow);

    private static Formula SignBounds()
    {
        Formula n = F.Id("n"), d = F.Id("d"), j = F.Id("j"), i = F.Id("i");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula game = DeltaOf(n, d);
        Formula parity(string name, byte[] least, byte value) => Paren(Seq(d, Sp, Name(name), Sp, Land,
            Sp, d, Sp, Ge, Sp, D(least), Sp, Rightarrow, Sp, game, Sp, Ge, Sp, D(value)));
        Formula volume = Seq(Sum, Underscore, Grp(i, Sp, Eq, Sp, D(0)), Caret, Grp(Rho), Sp,
            new Formula.Apply(F.Id("C"), [d, i]));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n, Comma, Sp, d), n, Sp, Ge, Sp, D(2), Sp, Land, Sp, d, Sp, Ge, Sp, D(1),
                Sp, Rightarrow),
            Seq(Paren(Seq(Forall, Sp, j, Sp, InMacro, Sp, nat, Comma, Sp,
                new Formula.Power(D(2), j), Sp, Le, Sp, d, Sp, Land, Sp, j, Sp, Equiv, Sp, d,
                Sp, Pmod, Grp(D(2)), Sp, Rightarrow, Sp, j, Sp, Le, Sp, game)), Sp, Land),
            Seq(parity("odd", [7], 3), Sp, Land, Sp, parity("even", [1, 2], 4), Sp, Land),
            Seq(game, Sp, Le, Sp, DeltaOf(D(2), d), Sp, Land),
            Seq(Paren(Seq(Forall, Sp, Rho, Sp, InMacro, Sp, nat, Comma, Sp, d, Sp, volume, Sp, Lt, Sp,
                new Formula.Power(D(2), d), Sp, Rightarrow, Sp, game, Sp, Le, Sp, d, Sp, Minus,
                Sp, D(2), Rho, Sp, Minus, Sp, D(2)))),
        ]));
    }

    private static Formula SignValues()
    {
        Formula n = F.Id("n");
        Formula at(params byte[] d) => DeltaOf(n, D(d));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n), n, Sp, Ge, Sp, D(2), Sp, Rightarrow),
            Seq(Paren(Seq(at(2), Comma, Sp, at(3), Comma, Sp, at(4), Comma, Sp, at(5), Comma, Sp,
                    at(6), Comma, Sp, at(7), Comma, Sp, at(8), Comma, Sp, at(9), Comma, Sp,
                    at(1, 2))), Sp, Eq, Sp,
                Paren(Seq(D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(1), Comma, Sp, D(2),
                    Comma, Sp, D(3), Comma, Sp, D(2), Comma, Sp, D(3), Comma, Sp, D(4)))),
        ]));
    }

    private static Formula Lin(byte[] a, byte[] b, Formula n) =>
        Seq(D(a), n, Sp, Minus, Sp, D(b));

    private static Formula EvenValues()
    {
        Formula n = F.Id("n");
        Formula one(byte[] d, byte[] a, byte[] b) => Seq(R(n, D(d)), Sp, Eq, Sp, Lin(a, b, n));
        Formula two(byte[] d, byte[] a, byte[] b) =>
            Seq(D(2), R(n, D(d)), Sp, Eq, Sp, Lin(a, b, n));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n), EvenHyp(n)),
            Seq(one([2], [2], [1]), Comma, Sp, two([3], [5], [2]), Comma, Sp,
                one([4], [3], [1]), Comma),
            Seq(two([5], [7], [4]), Comma, Sp, one([6], [4], [2]), Comma, Sp,
                two([7], [9], [4]), Comma),
            Seq(one([8], [5], [3]), Comma, Sp, two([9], [1, 1], [6]), Comma, Sp,
                one([1, 2], [7], [4])),
        ]));
    }

    private static Formula PairsSuffice()
    {
        Formula n = F.Id("n"), d = F.Id("d");
        return Disp(Seq(ForAllNat(n, Comma, Sp, d), n, Sp, Ge, Sp, D(1), Sp, Land, Sp, d, Sp, Ge, Sp,
            D(2), Sp, Rightarrow, Sp, Paren(Seq(R(n, d), Sp, Eq, Sp, P(n, d), Sp, Leftrightarrow, Sp, n, Sp,
                Name("odd"), Sp, Lor, Sp, d, Sp, InMacro, Sp,
                Seq(OpenBrace, D(2), Comma, Sp, D(3), Comma, Sp, D(5), CloseBrace)))));
    }

    private static Formula Excess()
    {
        Formula n = F.Id("n"), d = F.Id("d"), j = F.Id("j"), b = F.Id("B");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n, Comma, Sp, d), EvenHyp(n)),
            Seq(Paren(Seq(Forall, Sp, j, Sp, InMacro, Sp, nat, Comma, Sp,
                new Formula.Power(D(2), j), Sp, Le, Sp, d, Sp, Land, Sp, j, Sp, Equiv, Sp, d,
                Sp, Pmod, Grp(D(2)), Sp, Rightarrow, Sp, j, Sp, Minus, Sp,
                Paren(Seq(d, Sp, Name("mod"), Sp, D(2))), Sp, Le, Sp, D(2),
                Paren(Seq(R(n, d), Sp, Minus, Sp, P(n, d))))), Sp, Land),
            Paren(Seq(Forall, Sp, b, Sp, InMacro, Sp, nat, Comma, Sp,
                D(2), Sp, Cdot, Sp, new Formula.Power(D(4), b), Sp, Le, Sp, d, Sp,
                Rightarrow, Sp, P(n, d), Sp, Plus, Sp, b, Sp, Le, Sp, R(n, d))),
        ]));
    }
}
