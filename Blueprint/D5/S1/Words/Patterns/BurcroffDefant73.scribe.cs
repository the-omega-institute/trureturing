using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Patterns;

internal sealed class BurcroffDefant73Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Patterns/BurcroffDefant73.";
    private const string Containment =
        "D5/S1/Words/Patterns/DerangementRatioNonconvergence.Contains";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/burcroffdefant2020powers");
    private static readonly LibraryNoteRef ThreeOrders =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beameblaishuynhngoc2009lcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Powerfully avoiding the skew sum of an increasing pattern and a singleton bounds the permutation order.",
        H("Burcroff–Defant Conjecture 7.3 on permutation powers"),
        Blocks(
            Paragraph(Text("Positions and values in Fin(n) are zero-based. Classical pattern "
                + "containment uses "), Ref(Containment), Text(", an order embedding of positions "
                + "with equivalence of strict value comparisons. A permutation is composed as a "
                + "map, with the right factor applied first.")),
            Node("skewPattern", "The increasing pattern skew-summed with a singleton",
                Disp(Seq(Pattern(), Sp, Eq, Sp, ApplyNamed("finRotate", Seq(T(), Plus, D(1))))),
                DescribeRole.Definition,
                "This permutation of Fin(t+1) has values 1, 2, …, t, 0. With one-based values it "
                + "is the paper's pattern 23…(t+1)1."),
            Node("contains_skewPattern_iff", "Subsequence form of containment",
                ContainsStatement(), DescribeRole.Theorem,
                "Restrict the embedding to the first t positions for the forward implication. "
                + "For the reverse implication, append r to x. The value comparison for two "
                + "initial positions is increasing and the last value is smaller than all "
                + "initial values. This uses the same classical containment predicate."),
            Node("PowerAvoids", "Avoidance in every positive power",
                Disp(Seq(Avoids(), Sp, Leftrightarrow, Sp,
                    Forall, Sp, K(), Colon, Sp, Nat(), Comma, Sp, D(0), Sp, Lt, Sp, K(), Sp,
                    Implies, Sp, Neg, Sp, Contains(Seq(Pi, Caret, Grp(K()))))),
                DescribeRole.Definition,
                "The positive exponents include an identity power because each permutation "
                + "has finite order. When t is positive, the identity also avoids the pattern "
                + "directly, so the proof can use exponent zero."),
            Node("cycleLengthLCM", "A common multiple of the cycle lengths",
                Disp(Seq(Lcm(), Sp, Eq, Sp, ApplyNamed("lcm", Seq(D(1), Comma, Dot, Dot, Dot, Comma, Bound())))),
                DescribeRole.Definition,
                "The least common multiple runs over the positive lengths from 1 through "
                + "2(t−1)³, inclusive. At t = 0 and t = 1 the interval is empty and its LCM is 1."),
            Node("card_le_of_cycleOn", "Uniform bound for a cycle",
                Disp(Seq(D(2), Sp, Le, Sp, T(), Sp, Implies, Sp, Avoids(), Sp, Implies, Sp,
                    ApplyNamed("IsCycleOn", Pi, S()), Sp, Implies, Sp,
                    ApplyNamed("card", S()), Sp, Le, Sp, Bound())),
                DescribeRole.Theorem,
                "Here n and t are natural numbers, π is a permutation of Fin(n), and s is a "
                + "finite subset of Fin(n) on which π acts as one cycle. This includes the "
                + "singleton identity at t = 1, which powerfully avoids 21 and has cardinality "
                + "1 while the cubic bound is 0. The single orbit ensures that inverse powers "
                + "visit the whole subset. For t = 2 the identity on three points powerfully "
                + "avoids 231 and preserves the full carrier, whose three singleton orbits "
                + "give a total cardinality exceeding the bound 2. "
                + "First-power avoidance also falls short. The 3-cycle 312 in one-based "
                + "notation avoids 231, but its square is 231. Its size and order are both 3, "
                + "so it violates the cycle bound and the divisibility by 2 at t = 2. "
                + "The proof uses avoidance for the powers g, h, and d below. Increasing "
                + "relabeling preserves pattern avoidance in every positive power. The empty "
                + "subset has cardinality zero. In the nonempty case let N be its cardinality, "
                + "b = floor((N−1)/2), and top = N−1. A power d sends top to 0. Among the N "
                + "exponents for g, the preimages of 0 and top each visit every position once. "
                + "At most 2b exponents fail one of the two lower cutoffs, so choose g with "
                + "both preimages at least b. Put h = d ∘ g, whose preimage of 0 is the "
                + "preimage of top under g. Order the first b+1 positions by x, g(x), and h(x). "
                + "A chain of t points shared by any pair gives an increasing subsequence at "
                + "or before the preimage of 0 of g, h, or d, respectively. Its final point "
                + "cannot map to 0 because t is at least two. Appending that preimage would "
                + "give the forbidden pattern. For each pair of orders, rank a point by its "
                + "longest ending common chain, counting edges from zero. Any two distinct "
                + "points agree in direction in at least one pair of orders. The corresponding "
                + "rank increases, so the three ranks inject the b+1 points into "
                + "{0,…,t−2}³. Thus b+1 ≤ (t−1)³ and N ≤ 2(t−1)³.",
                AssessedProvenance.FromRepo(ThreeOrders)),
            Node("orderOf_dvd_cycleLengthLCM", "Divisibility of the order",
                Disp(Seq(Avoids(), Sp, Implies, Sp,
                    ApplyNamed("Divides", ApplyNamed("ord", Pi), Lcm()))),
                DescribeRole.Theorem,
                "This holds for natural n and t and a permutation π of Fin(n). At t = 0 any "
                + "point witnesses the singleton pattern in the first power, so avoidance "
                + "forces empty degree. At t = 1 the first power has no inversions, so π is "
                + "the increasing permutation. In both cases π is the identity and its order "
                + "is 1. For t ≥ 2 each moved point lies in a cycle whose length divides "
                + "the least common multiple. Raising π to that "
                + "multiple fixes these points as well as the fixed points. The multiple "
                + "divides (2(t−1)³)!, giving the factorial bound used for finiteness. For "
                + "Question 7.2, take t = 3. The cycle bound is 16 and every order divides "
                + "720720, the least common multiple of 1 through 16. The exact set Ξ(2341) "
                + "lies outside this result."),
            Node("Xi", "Possible orders in arbitrary positive degree",
                XiStatement(), DescribeRole.Definition,
                "The variable a is a natural number. The witness n can be any positive "
                + "degree. Each witnessed order is positive because the permutation lies in "
                + "a finite symmetric group."),
            Node("xi_one", "Exactly one order for the pattern 21",
                Disp(Seq(XiAt(D(1)), Sp, Eq, Sp, OpenBrace, D(1), CloseBrace)),
                DescribeRole.Theorem,
                "Avoidance at exponent one rules out every inversion, forcing the finite "
                + "permutation to be strictly increasing and hence the identity. The "
                + "identity in degree one realizes order one."),
            Node("conjecture73", "Finiteness for every positive parameter",
                Disp(Seq(Forall, Sp, T(), Colon, Sp, Nat(), Comma, Sp, D(0), Sp, Lt, Sp, T(),
                    Sp, Implies, Sp, ApplyNamed("Finite", XiAt(T())))),
                DescribeRole.Theorem,
                "At t = 1 the order set is a singleton. For t ≥ 2 it is a subset of the "
                + "finite interval from 0 through (2(t−1)³)!. This proves Conjecture 7.3.",
                AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("burcroff-defant-conjecture-7-3"), ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string name, string title, Formula formula, DescribeRole role,
        string prose, AssessedProvenance? provenance = null, OpenProblemResolutionClaim? claim = null) =>
        Describe.Lean(DescribeId.Create("burcroff-defant-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            provenance ?? AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role, claim);

    private static Formula T() => F.Id("t");
    private static Formula K() => F.Id("k");
    private static Formula S() => F.Id("s");
    private static Formula N() => F.Id("n");
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula ApplyNamed(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Pattern() => ApplyNamed("skewPattern", T());
    private static Formula Contains(Formula permutation) => ApplyNamed("Contains", Pattern(), permutation);
    private static Formula Avoids() => ApplyNamed("PowerAvoids", T(), Pi);
    private static Formula Lcm() => ApplyNamed("cycleLengthLCM", T());
    private static Formula XiAt(Formula parameter) => new Formula.Apply(Xi, [parameter]);
    private static Formula Bound() => Seq(D(2), Times, Open, T(), Minus, D(1), Close, Caret, Grp(D(3)));

    private static Formula ContainsStatement()
    {
        var x = F.Id("x");
        var r = F.Id("r");
        var i = F.Id("i");
        var finN = ApplyNamed("Fin", N());
        var finT = ApplyNamed("Fin", T());
        var xi = new Formula.Apply(x, [i]);
        return Disp(Seq(Contains(Pi), Sp, Leftrightarrow, Sp, Exists, Sp, x, Colon, Sp,
            finT, Sp, To, Sp, finN, Comma, Sp, r, Colon, Sp, finN, Comma, Sp,
            ApplyNamed("StrictMono", x), Sp, Land, Sp,
            ApplyNamed("StrictMono", Seq(Pi, Sp, Circ, Sp, x)), Sp, Land, Sp,
            Open, Forall, Sp, i, Colon, Sp, finT, Comma, Sp, xi, Sp, Lt, Sp, r, Close, Sp, Land, Sp,
            Open, Forall, Sp, i, Colon, Sp, finT, Comma, Sp, new Formula.Apply(Pi, [r]), Sp, Lt, Sp,
            new Formula.Apply(Pi, [xi]), Close));
    }

    private static Formula XiStatement()
    {
        var a = F.Id("a");
        return Disp(Seq(XiAt(T()), Sp, Eq, Sp, OpenBrace, a, Colon, Sp, Nat(), Sp, Mid, Sp,
            Exists, Sp, N(), Colon, Sp, Nat(), Comma, Sp, D(0), Sp, Lt, Sp, N(), Sp, Land, Sp,
            Exists, Sp, Pi, Colon, Sp, ApplyNamed("Perm", ApplyNamed("Fin", N())), Comma, Sp,
            Avoids(), Sp, Land, Sp, ApplyNamed("ord", Pi), Sp, Eq, Sp, a, CloseBrace));
    }
}
