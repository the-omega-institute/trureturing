using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class OrthantLocalityBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hole positions at the corners of the neighbour blocks turn the orthant locality radius into a sign-matrix game.",
        H("Orthant Locality Radius: Pair Bound and Sign Games"),
        Blocks(
            Paragraph(Text(
                "Write r(n,d) for the least radius of OrthantLocality: the least ρ for which a "
                    + "ρ-local cell map T on {0, …, 2n−1}^d satisfies U∘T = G∘U, where U reads "
                    + "full orthant blocks of side n and G takes the OR over the closed Hamming "
                    + "neighbourhood of each block label. By the hole criterion, r(n,d) is the "
                    + "least ρ such that, for every choice of one hole h_0 in the block B_0 and "
                    + "one hole h_i in each neighbour block B_{e_i}, some cell of B_0 lies within "
                    + "Manhattan distance ρ of all d+1 holes.")),
            Paragraph(Text(
                "For a cell p of B_0 put s_k = 2p_k − (n−1). A hole of B_{e_i} at a corner, with "
                    + "coordinate 2n−1 on axis i and 0 or n−1 elsewhere, satisfies "
                    + "2 dist(p,h) = (d+2)(n−1) + 2 + (A s)_i for a sign row A_i with A_ii = −1. "
                    + "When n is even, s ranges over the odd integer vectors with |s_k| ≤ n−1. "
                    + "This is the source of the two games below.")),
            Describe.Lean(
                DescribeId.Create("orthant-bounds-sign-game"),
                DeclarationHandle.Create(Prefix + "delta_isGreatest"),
                H("The sign game is a largest threshold"),
                StatementSource.FromAuthor(DeltaGame()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The number δ_n(d) is defined as the max over sign matrices A in "
                            + "{−1,1}^{d×d} of the min over s in S_n of the max over rows i of "
                            + "(A s)_i. The statement says that this max-min is attained and "
                            + "equals the largest threshold k that some single sign matrix "
                            + "forces on every vector of S_n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-bounds-punctured-game"),
                DeclarationHandle.Create(Prefix + "eps_isGreatest"),
                H("The punctured sign game is a largest threshold"),
                StatementSource.FromAuthor(EpsGame()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here ⟨σ,s⟩ is the dot product. The number ε(d) is defined as the max "
                            + "over A and σ of the min over s in {−1,1}^d of max(max_i (A s)_i, "
                            + "⟨σ,s⟩ − 4). The extra term records the hole h_0 of the target "
                            + "block. If h_0 has coordinates 0 or n−1 with signs σ, then "
                            + "2 dist(p,h_0) = d(n−1) + ⟨σ,s⟩ = (d+2)(n−1) + 2 + (⟨σ,s⟩ − 2n), and "
                            + "2n = 4 for width two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-bounds-pair-bound"),
                DeclarationHandle.Create(Prefix + "pairBound_le_localityRadius"),
                H("Two holes give a lower bound, exact for odd width"),
                StatementSource.FromAuthor(PairBound()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The number P(n,d) equals ⌈(d+2)(n−1)/2⌉ + 1. The holes (2n−1, 0, 0, …) "
                            + "in B_{e_1} and (0, 2n−1, n−1, …, n−1) in B_{e_2} are at Manhattan "
                            + "distance (d+2)(n−1) + 2, so by the triangle inequality a common "
                            + "observer is at distance at least half of that, rounded up, from one "
                            + "of them, and this is P(n,d). For odd n = 2m+1 the central cell "
                            + "(m, …, m) is within (d+2)m + 1 = P(n,d) of every hole of the "
                            + "closed neighbourhood. For d = 3 this is the width-n radius "
                            + "of WideOctantLocality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-bounds-even-width"),
                DeclarationHandle.Create(Prefix + "localityRadius_even_bounds"),
                H("Even width is bracketed by the sign games"),
                StatementSource.FromAuthor(EvenBounds()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Put L = (d+2)(n−1)/2 + 1; the bounds read L + δ_n(d)/2 ≤ r(n,d) ≤ "
                            + "L + max(δ_2(d), d−2n)/2. For the lower bound, take an optimal "
                            + "sign matrix A and multiply each column j by −A_jj; this makes the "
                            + "diagonal −1 and maps S_n to itself. Place the hole of B_{e_i} at "
                            + "the corner given by row i. Any observer p "
                            + "then has a row with 2 dist(p,h_i) ≥ (d+2)(n−1) + 2 + δ_n(d).")),
                    Paragraph(Text(
                        "For the upper bound, n = 2m and the observers are the central cells "
                            + "with coordinates m−1 or m, encoded by s in {−1,1}^d. A hole "
                            + "coordinate below m or at least m gives a sign, so the holes give a "
                            + "sign matrix, and the game value δ_2(d) supplies an s whose cell "
                            + "is close to every neighbour hole. The hole of B_0 is within dn/2 "
                            + "of that cell, and dn = (d+2)(n−1) + 2 + (d−2n), which is the source "
                            + "of the term d−2n. When d ≤ 2n + δ_2(d) and δ_n(d) = δ_2(d), the two "
                            + "bounds meet."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-bounds-width-two"),
                DeclarationHandle.Create(Prefix + "localityRadius_two"),
                H("Width two is given exactly by the punctured game"),
                StatementSource.FromAuthor(WidthTwo()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n = 2 every cell of B_0 is central, and every hole coordinate off "
                            + "its own axis is 0 or 1, which is extreme. The corner argument and "
                            + "the central-cell argument then compute the same quantity, now "
                            + "including the hole of the target block, and give the exact value "
                            + "in every dimension d ≥ 1."))),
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
    private static Formula EpsOf(Formula d) => new Formula.Apply(Varepsilon, [d]);
    private static Formula Ints() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Signs(Formula exponent) =>
        new Formula.Power(Seq(OpenBrace, Minus, D(1), Comma, Sp, D(1), CloseBrace), exponent);
    private static Formula Row(Formula i) =>
        Sub(Paren(Seq(F.Id("A"), Sp, F.Id("s"))), i);
    private static Formula Base(Formula n, Formula d) =>
        Seq(Paren(Seq(d, Sp, Plus, Sp, D(2))), Paren(Seq(n, Sp, Minus, Sp, D(1))), Sp, Plus, Sp, D(2));

    private static Formula DeltaGame()
    {
        Formula n = F.Id("n"), d = F.Id("d"), k = F.Id("k"), i = F.Id("i"), j = F.Id("j");
        Formula s = F.Id("s"), a = F.Id("A");
        Formula box = Sub(F.Id("S"), n);
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n, Comma, Sp, d), n, Sp, Ge, Sp, D(2), Sp, Land, Sp, d, Sp, Ge, Sp, D(1),
                Sp, Rightarrow),
            Seq(DeltaOf(n, d), Sp, Eq, Sp, Max, Sp, OpenBrace, k, Sp, InMacro, Sp, Ints(), Sp,
                Mid, Sp, Exists, Sp, a, Sp, InMacro, Sp, Signs(Seq(d, Sp, Times, Sp, d)), Comma, Sp,
                Forall, Sp, s, Sp, InMacro, Sp, box, Comma, Sp, Exists, Sp, i, Comma, Sp,
                k, Sp, Le, Sp, Row(i), CloseBrace, Comma),
            Seq(box, Sp, Eq, Sp, OpenBrace, s, Sp, InMacro, Sp, new Formula.Power(Ints(), d), Sp,
                Mid, Sp, Forall, Sp, j, Comma, Sp, Sub(s, j), Sp, Name("odd"), Sp, Land, Sp,
                new Formula.Absolute(Sub(s, j)), Sp, Le, Sp, n, Sp, Minus, Sp, D(1), CloseBrace),
        ]));
    }

    private static Formula EpsGame()
    {
        Formula d = F.Id("d"), k = F.Id("k"), i = F.Id("i"), s = F.Id("s"), a = F.Id("A");
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(d), d, Sp, Ge, Sp, D(1), Sp, Rightarrow),
            Seq(EpsOf(d), Sp, Eq, Sp, Max, Sp, OpenBrace,
                k, Sp, InMacro, Sp, Ints(), Sp, Mid, Sp, Exists, Sp, a, Sp, InMacro, Sp,
                Signs(Seq(d, Sp, Times, Sp, d)), Comma, Sp, Exists, Sp, SigmaLower, Sp, InMacro, Sp,
                Signs(d), Comma),
            Seq(Forall, Sp, s, Sp, InMacro, Sp, Signs(d), Comma, Sp,
                Paren(Seq(Exists, Sp, i, Comma, Sp, k, Sp, Le, Sp, Row(i))), Sp, Lor, Sp,
                k, Sp, Le, Sp, Langle, Sp, SigmaLower, Comma, Sp, s, Rangle, Sp, Minus, Sp, D(4),
                CloseBrace),
        ]));
    }

    private static Formula PairBound()
    {
        Formula n = F.Id("n"), d = F.Id("d");
        Formula value = Seq(new Formula.Floor(new Formula.Fraction(
            Seq(Paren(Seq(d, Sp, Plus, Sp, D(2))), Paren(Seq(n, Sp, Minus, Sp, D(1))), Sp, Plus,
                Sp, D(1)), D(2))), Sp, Plus, Sp, D(1));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n, Comma, Sp, d), n, Sp, Ge, Sp, D(1), Sp, Land, Sp, d, Sp, Ge, Sp, D(2),
                Sp, Rightarrow),
            Seq(P(n, d), Sp, Le, Sp, R(n, d), Sp, Land, Sp,
                Paren(Seq(n, Sp, Name("odd"), Sp, Rightarrow, Sp, R(n, d), Sp, Eq, Sp, P(n, d))),
                Comma),
            Seq(P(n, d), Sp, Eq, Sp, value),
        ]));
    }

    private static Formula EvenBounds()
    {
        Formula n = F.Id("n"), d = F.Id("d"), two = D(2);
        Formula twoR = Seq(D(2), R(n, d));
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(n, Comma, Sp, d), n, Sp, Name("even"), Sp, Land, Sp, n, Sp, Ge, Sp, D(2),
                Sp, Land, Sp, d, Sp, Ge, Sp, D(1), Sp, Rightarrow),
            Seq(Base(n, d), Sp, Plus, Sp, DeltaOf(n, d), Sp, Le, Sp, twoR, Sp, Le, Sp, Base(n, d),
                Sp, Plus, Sp, Max, Paren(Seq(DeltaOf(two, d), Comma, Sp, d, Sp, Minus, Sp, D(2), n)),
                Sp, Land),
            Seq(Paren(Seq(d, Sp, Le, Sp, D(2), n, Sp, Plus, Sp, DeltaOf(two, d), Sp, Land, Sp,
                DeltaOf(n, d), Sp, Eq, Sp, DeltaOf(two, d), Sp, Rightarrow, Sp, twoR, Sp, Eq, Sp,
                Base(n, d), Sp, Plus, Sp, DeltaOf(n, d)))),
        ]));
    }

    private static Formula WidthTwo()
    {
        Formula d = F.Id("d");
        return Disp(Seq(ForAllNat(d), d, Sp, Ge, Sp, D(1), Sp, Rightarrow, Sp, D(2), R(D(2), d), Sp, Eq, Sp,
            d, Sp, Plus, Sp, D(4), Sp, Plus, Sp, EpsOf(d)));
    }
}
