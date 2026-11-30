using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class ShahBruhatSlideRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/shah2026scnp");

    private static readonly Formula N = F.Id("n"), U = F.Id("u"), W = F.Id("w"),
        C = F.Id("c"), Other = F.Id("d"), Tail = F.Id("t"),
        P = F.Id("p"), Q = F.Id("q"), I = F.Id("i"), J = F.Id("j"), K = F.Id("k"),
        M = F.Id("m"), E = F.Id("e");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula PairType = Seq(Nat, Sp, Times, Sp, Nat);
    private static readonly Formula Word = Call("List", Nat);
    private static readonly Formula Steps = Call("List", Parenthesized(PairType));
    private static readonly Formula Empty = Seq(OpenBracket, CloseBracket);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strong Bruhat interval [12435, 53142] is bad and contains no slide between competing chains.",
        H("A bad Bruhat interval with no slide between competing chains"),
        Blocks(
            Node("swap", "Position transposition", SwapFormula(),
                "A permutation is written in one-line notation. Values run from 1 to n, while positions and variable indices start at 0. The two assignments use the original entries of u.", "swap"),
            Node("cover", "Strong Bruhat cover", CoverFormula(),
                "Definition 1.1 exchanges increasing entries at a pair of valid positions when no intervening position carries a value strictly between those entries.", "Cover"),
            Node("chain", "Saturated chains", ChainFormula(),
                "The empty list stays at its start. A nonempty list is a chain exactly when its first pair gives a cover and the remaining list is a chain from the resulting permutation to the end.", "Chain"),
            Node("monomial", "Support of the chain product", MonomialFormula(),
                "The label of (a,b) is the sum of the variables with indices in [a,b). Expanding the product chooses one such variable at each step and increments its exponent. The empty product has the all-zero exponent vector. Positive coefficients ensure that each exponent vector obtained this way belongs to the support.", "HasMonomial"),
            Node("bad-pair", "Bad pairs", BadFormula(),
                "The endpoints must admit a saturated chain. The positive sum in Definition 1.2 has support equal to the union of the individual chain supports, since the factorial denominator is a positive scalar. A bad pair has no chain attaining that union.", "BadPair"),
            Node("window-count", "Window counts", CountFormula(),
                "The half-open window [i,j) represents all variables from i through j−1. The count is the number of steps whose entire label lies in that window, including repeated labels if they occur.", "windowCount"),
            Node("window-order", "Order on window vectors", WindowOrderFormula(),
                "The componentwise comparison runs over every nonempty contiguous window in the n−1 variables.", "WindowLE"),
            Node("competing", "Competing chains", CompetingFormula(),
                "Definition 1.7 takes minimal window vectors. A chain competes when every chain with a componentwise smaller or equal window vector also has a componentwise larger or equal vector. Distinct chains with the same minimal vector all compete.", "Competing"),
            Node("slide", "Sliding the first value transposition", SlideFormula(),
                "The second chain keeps the remaining position pairs in order and appends a final position pair. The fold applies those remaining swaps to the common start. The first and relocated swaps exchange the same values. Both swaps are covers, so their value pairs are written in increasing order.", "Slide"),
            Node("claim", "Shah's Open Problem 3", ClaimFormula(),
                "For every dimension and every bad pair of permutations, the question asks whether there are two competing chains related by the slide of Example 4.2. The permutation conditions compare each one-line list with the list of values from 1 through n.", "claim"),
            Describe.Lean(DescribeId.Create("shah-bruhat-slide-result"), DeclarationHandle.Create(Prefix + "result"),
                H("The interval [12435, 53142]"), StatementSource.FromAuthor(Disp(Neg(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In this interval in S₅, every saturated chain has six steps. The cover enumeration checks that every S₅ cover stays in S₅ and raises inversion rank by one. The endpoints have ranks 1 and 7. The monomials with exponent vectors (1,2,0,3) and (4,1,0,1) each occur in a chain support. No chain support contains both, so the pair is bad. Comparing the distinct window vectors identifies the competing chains. Their five-step tails are disjoint from their five-step prefixes, which excludes a slide for every choice of the final position pair."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("shah-2026-bruhat-slide"), ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string id, string title, Formula formula, string prose, string declaration) =>
        Describe.Lean(DescribeId.Create("shah-bruhat-slide-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Par(Formula x) => Parenthesized(x);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, x, Sp, Colon, Sp, type, Comma, Sp, body);
    private static Formula Some(Formula x, Formula type, Formula body) =>
        Seq(Exists, Sp, x, Sp, Colon, Sp, type, Comma, Sp, body);
    private static Formula Neg(Formula p) => new Formula.Not(Par(p));
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula First(Formula p) => Call("fst", p);
    private static Formula Second(Formula p) => Call("snd", p);
    private static Formula Entry(Formula u, Formula i) => Call("getD", u, i, D(0));
    private static Formula Pair(Formula a, Formula b) => Par(Seq(a, Comma, Sp, b));
    private static Formula Swap(Formula u, Formula p) => Call("swap", u, p);
    private static Formula Cover(Formula u, Formula p) => Call("Cover", u, p);
    private static Formula Chain(Formula u, Formula w, Formula c) => Call("Chain", u, w, c);
    private static Formula Support(Formula c, Formula m) => Call("HasMonomial", N, c, m);
    private static Formula BadPair() => Call("BadPair", N, U, W);
    private static Formula Count(Formula c) => Call("windowCount", c, I, J);
    private static Formula WindowOrder(Formula c, Formula d) => Call("WindowLE", N, c, d);
    private static Formula Competing(Formula c) => Call("Competing", N, U, W, c);
    private static Formula Slide() => Call("Slide", U, C, Other);

    private static Formula SwapFormula()
    {
        Formula a = First(P), b = Second(P);
        return All(U, Word, All(P, PairType, Equal(Swap(U, P),
            Call("set", Call("set", U, a, Entry(U, b)), b, Entry(U, a)))));
    }

    private static Formula CoverFormula()
    {
        Formula a = First(P), b = Second(P);
        Formula noIntermediate = All(K, Nat, Imp(Less(a, K), Imp(Less(K, b),
            Neg(And(Less(Entry(U, a), Entry(U, K)), Less(Entry(U, K), Entry(U, b)))))));
        Formula conditions = And(Less(a, b), And(Less(b, Call("length", U)),
            And(Less(Entry(U, a), Entry(U, b)), noIntermediate)));
        return All(U, Word, All(P, PairType, Iff(Cover(U, P), conditions)));
    }

    private static Formula ChainFormula()
    {
        Formula cons = Iff(Chain(U, W, Call("cons", P, Tail)), And(Cover(U, P), Chain(Swap(U, P), W, Tail)));
        return All(U, Word, All(W, Word, And(Iff(Chain(U, W, Empty), Equal(U, W)),
            All(P, PairType, All(Tail, Steps, cons)))));
    }

    private static Formula MonomialFormula()
    {
        Formula zeros = Call("replicate", new Formula.Binary(N, FormulaBinaryOperator.Subtract, D(1)), D(0));
        Formula increment = Call("modify", E, K, F.Id("succ"));
        Formula step = Some(K, Nat, And(Le(First(P), K), And(Less(K, Second(P)),
            Some(E, Word, And(Support(Tail, E), Equal(M, increment))))));
        return All(N, Nat, All(M, Word, And(Iff(Support(Empty, M), Equal(M, zeros)),
            All(P, PairType, All(Tail, Steps, Iff(Support(Call("cons", P, Tail), M), step))))));
    }

    private static Formula BadFormula()
    {
        Formula union = Some(Other, Steps, And(Chain(U, W, Other), Support(Other, M)));
        Formula dominant = Some(C, Steps, And(Chain(U, W, C), All(M, Word, Iff(Support(C, M), union))));
        return All(N, Nat, All(U, Word, All(W, Word,
            Iff(BadPair(), And(Some(C, Steps, Chain(U, W, C)), Neg(dominant))))));
    }

    private static Formula CountFormula()
    {
        Formula contained = Seq(Lambda, Sp, P, Sp, Colon, Sp, PairType, Comma, Sp,
            And(Le(I, First(P)), Le(Second(P), J)));
        return All(C, Steps, All(I, Nat, All(J, Nat, Equal(Count(C),
            Call("length", Call("filter", Par(contained), C))))));
    }

    private static Formula WindowOrderFormula()
    {
        Formula comparison = All(I, Nat, All(J, Nat,
            Imp(Less(I, J), Imp(Less(J, N), Le(Count(C), Count(Other))))));
        return All(N, Nat, All(C, Steps, All(Other, Steps, Iff(WindowOrder(C, Other), comparison))));
    }

    private static Formula CompetingFormula()
    {
        Formula minimal = All(Other, Steps,
            Imp(Chain(U, W, Other), Imp(WindowOrder(Other, C), WindowOrder(C, Other))));
        return All(N, Nat, All(U, Word, All(W, Word, All(C, Steps,
            Iff(Competing(C), And(Chain(U, W, C), minimal))))));
    }

    private static Formula SlideFormula()
    {
        Formula v = Call("foldl", F.Id("swap"), U, Tail);
        Formula valuePair = Equal(Pair(Entry(U, First(P)), Entry(U, Second(P))),
            Pair(Entry(v, First(Q)), Entry(v, Second(Q))));
        Formula singleton = Seq(OpenBracket, Q, CloseBracket);
        Formula rotation = Some(P, PairType, Some(Tail, Steps, Some(Q, PairType,
            And(Equal(C, Call("cons", P, Tail)), And(Equal(Other, Call("append", Tail, singleton)), valuePair)))));
        return All(U, Word, All(C, Steps, All(Other, Steps,
            Iff(Slide(), And(new Formula.Relation(C, FormulaRelationOperator.NotEqual, Other), rotation)))));
    }

    private static Formula ClaimFormula()
    {
        Formula values = Call("rangeFromOne", N);
        Formula slides = Some(C, Steps, Some(Other, Steps, And(Competing(C), And(Competing(Other), Slide()))));
        return Iff(F.Id("claim"), All(N, Nat, All(U, Word, All(W, Word,
            Imp(Call("Perm", U, values), Imp(Call("Perm", W, values), Imp(BadPair(), slides)))))));
    }
}
