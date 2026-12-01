using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning;

internal sealed class BurnsideBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of isomorphism classes of simple graphs of order n is asymptotic to the labeled count divided by n factorial. Grouping the nonidentity terms of the Burnside sum by permutation support also gives an explicit adjacent-order bound.",
        H("Burnside bounds for simple graph isomorphism classes"),
        Blocks(
            Paragraph(Text("Write "), Math(GraphCount(n)), Text(" for the number of graph isomorphism classes."),
                Text(" Its normalization is "), Math(Over(Mul(GraphCount(n), Seq(n, Bang)), Pow(D(2), PairCount(n)))), Text(".")),
            Definition("nonidentityBurnsideRemainder", "Nonidentity remainder",
                AtOrder(EqTo(Remainder(n), Seq(Sum, Underscore, Grp(OtherPermutations()),
                    Sp, Over(Pow(D(2), EdgeOrbits()), Pow(D(2), PairCount(n)))))),
                "The identity permutation contributes one to the normalized sum. Each other contribution counts the edge sets fixed by its permutation, divided by the number of labeled graphs."),
            Theorem("normalizedGraphCount_eq_one_add_remainder", "Identity term and remainder",
                AtOrder(EqTo(Normalized(n), Bin(D(1), Plus, Remainder(n)))),
                "Separate the identity term in the exact Burnside count."),
            Theorem("remainder_nonneg", "Nonnegative remainder", AtOrder(Le(D(0), Remainder(n))),
                "Each permutation contributes a nonnegative summand."),
            Theorem("one_le_normalizedGraphCount", "Lower bound for the normalized count",
                AtOrder(Le(D(1), Normalized(n))),
                "The identity term supplies the lower bound at every order."),
            Theorem("twice_edgeOrbitCount_le", "Edge orbits and fixed pairs",
                AtPermutation(Le(Mul(D(2), EdgeOrbits()), Bin(PairCount(n), Plus, FixedEdges()))),
                "An orbit has either one fixed pair or at least two pairs."),
            Theorem("fixedEdgeCount_le", "Fixed pairs and moved vertices",
                AtPermutation(Le(FixedEdges(), Bin(PairCount(Bin(n, Minus, SupportSize())), Plus, Over(SupportSize(), D(2))))),
                "A fixed unordered pair consists of two fixed vertices or a transposition. The latter pairs are disjoint and use moved vertices."),
            Theorem("edgeOrbitCount_deficit_of_support", "Orbit deficit from support size",
                AtPermutation(Le(Over(Mul(SupportSize(), Parens(Bin(Bin(Mul(D(2), n), Minus, SupportSize()), Minus, D(2)))), D(4)), Deficit())),
                "Combine the fixed-pair estimate with the lower bound on the sizes of nontrivial orbits. The deficit and this bound are compared in the real numbers."),
            Theorem("edgeOrbitCount_deficit", "Linear lower bound for the orbit deficit",
                AtPermutation(Le(Over(Mul(SupportSize(), Parens(Bin(n, Minus, D(2)))), D(4)), Deficit())),
                "The support has size at most n. The subtraction of two in the lower bound is in the real numbers."),
            Theorem("card_permutations_with_support_size_le", "Number of permutations with prescribed support size",
                AtOrder(All(k, Nat, Le(Card(SetOf(Bin(p, InMacro, Permutations()), EqTo(SupportSize(), k))), Pow(n, k)))),
                "Choose the support and restrict the permutation to that subset. For each subset of size k, there are at most k factorial restrictions."),
            Definition("burnsideBase", "Base for the support estimate",
                AtOrder(EqTo(Base(n), Pow(D(2), Seq(Minus, Over(Bin(n, Minus, D(2)), D(4)))))),
                "The exponent is real, including at the small orders."),
            Definition("burnsideRate", "Geometric ratio of the support estimate",
                AtOrder(EqTo(Rate(n), Mul(n, Base(n)))),
                "The factor n accounts for the upper bound on the number of permutations at each support size."),
            Theorem("remainder_le_finite_geometric_sum", "Finite geometric majorant",
                AtOrder(Le(Remainder(n), Seq(Sum, Underscore, Grp(EqTo(k, D(2))), Caret, Grp(n), Sp, Pow(Rate(n), k)))),
                "Group the nonidentity terms by the number of moved vertices. A nonidentity permutation moves at least two vertices."),
            Theorem("remainder_le_geometric_tail", "Geometric tail bound",
                AtOrder(Imp(Bin(Rate(n), Lt, D(1)), Le(Remainder(n), Over(Pow(Rate(n), D(2)), Bin(D(1), Minus, Rate(n)))))),
                "When the geometric ratio is less than one, summing the infinite tail bounds the finite sum."),
            Theorem("burnsideRate_tendsto_zero", "Geometric ratio tends to zero",
                Limit(Rate(n), D(0)),
                "The ratio is a constant times n times a fixed geometric sequence whose base lies between zero and one."),
            Theorem("nonidentityBurnsideRemainder_tendsto_zero", "Nonidentity contribution tends to zero",
                Limit(Remainder(n), D(0)),
                "The remainder is squeezed between zero and the eventual geometric tail bound."),
            Theorem("normalizedGraphCount_tendsto_one", "Normalized graph count tends to one",
                Limit(Normalized(n), D(1)),
                "This is the classical unlabeled graph-count asymptotic credited to Pólya in Flajolet and Sedgewick, Example II.5. The Lean proof adds the identity term to the vanishing remainder."),
            Theorem("adjacentGraphCount_normalized_ratio_tendsto_one", "Normalized ratio of adjacent counts",
                Limit(Over(AdjacentRatio(n, Next), Leading(n, Next, n)), D(1)),
                "The normalized ratio agrees eventually with the quotient of the normalized counts at n and n+1."),
            Theorem("adjacentGraphCount_ratio_isEquivalent", "Adjacent graph-count equivalence",
                Equivalent(AdjacentRatio(n, Next), Leading(n, Next, n)),
                "The equivalence is as the order tends to infinity through the natural numbers."),
            Theorem("predecessorGraphCount_ratio_isEquivalent", "Predecessor graph-count equivalence",
                Equivalent(AdjacentRatio(Prev, n), Leading(n, Prev, Prev)),
                "Shift the index to the target order n. This is the quotient bounding the exceptional proportion in Lin and Pierson's Question 4.2.10."),
            Theorem("burnsideRate_lt_three_fifths", "Uniform geometric ratio bound",
                FromOrder24(Bin(Rate(n), Lt, Over(D(3), D(5)))),
                "The ratio at 24 is less than three fifths and subsequent terms are nonincreasing."),
            Theorem("remainder_lt_nine_tenths", "Uniform remainder bound",
                FromOrder24(Bin(Remainder(n), Lt, Over(D(9), D(1, 0)))),
                "Use the geometric tail bound with the strict bound of three fifths on its ratio."),
            Theorem("adjacentGraphCount_ratio_le", "Explicit bound on the adjacent graph-count ratio",
                FromOrder24(Le(AdjacentRatio(n, Next), Mul(D(2), Parens(Leading(n, Next, n))))),
                "The normalized count at n is below two and that at n+1 is at least one. At target order n+1 this yields the failure bound starting at order 25.")),
        []));

    private static DocumentBlock Definition(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Definition);

    private static DocumentBlock Theorem(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Theorem);

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            declaration == "normalizedGraphCount_tendsto_one"
                ? AssessedProvenance.FromLiterature(GraphEnumeration)
                : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static readonly LibraryNoteRef GraphEnumeration =
        LibraryNoteRef.Create("D5/L/flajolet2009analytic");

    private static readonly Formula n = F.Id("n");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula e = F.Id("e");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Next = Bin(n, Plus, D(1));
    private static readonly Formula Prev = Bin(n, Minus, D(1));

    private static Formula Op(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Bin(Formula left, Formula operation, Formula right) => Seq(left, Sp, operation, Sp, right);
    private static Formula EqTo(Formula left, Formula right) => Bin(left, Eq, right);
    private static Formula Le(Formula left, Formula right) => Bin(left, Leq, right);
    private static Formula Imp(Formula left, Formula right) => Bin(left, Longrightarrow, right);
    private static Formula Mul(Formula left, Formula right) => Bin(left, Cdot, right);
    private static Formula Over(Formula numerator, Formula denominator) => Seq(Frac, Grp(numerator), Grp(denominator));
    private static Formula Pow(Formula basis, Formula exponent) => Seq(basis, Caret, Grp(exponent));
    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);
    private static Formula SetOf(Formula element, Formula condition) =>
        Seq(OpenBrace, Sp, element, Sp, Mid, Sp, condition, Sp, CloseBrace);

    private static Formula All(Formula term, Formula type, Formula body) =>
        Seq(Forall, Sp, Bin(term, Colon, type), Comma, Sp, body);
    private static Formula AtOrder(Formula body) => All(n, Nat, body);
    private static Formula AtPermutation(Formula body) => AtOrder(All(p, Permutations(), body));
    private static Formula FromOrder24(Formula body) => AtOrder(Imp(Le(D(2, 4), n), body));

    private static Formula Permutations() => Seq(F.Id("S"), Underscore, Grp(n));
    private static Formula OtherPermutations() => Seq(Bin(p, InMacro, Permutations()), Comma, Sp, Bin(p, Neq, D(1)));
    private static Formula PairCount(Formula order) => Op("choose", order, D(2));
    private static Formula EdgeOrbits() => Op("edgeOrbitCount", p);
    private static Formula FixedEdges() =>
        Card(SetOf(Bin(e, Colon, Op("PossibleEdge", Op("Fin", n))), EqTo(Op("permuteEdge", p, e), e)));
    private static Formula SupportSize() => Card(Op("supp", p));
    private static Formula Deficit() => Bin(PairCount(n), Minus, EdgeOrbits());

    private static Formula GraphCount(Formula order) => Op("graphCount", order);
    private static Formula Normalized(Formula order) => Op("normalizedGraphCount", order);
    private static Formula Remainder(Formula order) => Op("nonidentityBurnsideRemainder", order);
    private static Formula Base(Formula order) => Op("burnsideBase", order);
    private static Formula Rate(Formula order) => Op("burnsideRate", order);
    private static Formula AdjacentRatio(Formula smaller, Formula larger) => Over(Mul(smaller, GraphCount(smaller)), GraphCount(larger));
    private static Formula Leading(Formula first, Formula second, Formula exponent) =>
        Mul(Mul(Parens(first), Parens(second)), Pow(Parens(Over(D(1), D(2))), exponent));
    private static Formula Limit(Formula body, Formula value) =>
        EqTo(Seq(Lim, Underscore, Grp(Bin(n, To, Infty)), Sp, body), value);
    private static Formula Equivalent(Formula left, Formula right) =>
        Bin(left, Sim, right);
}
