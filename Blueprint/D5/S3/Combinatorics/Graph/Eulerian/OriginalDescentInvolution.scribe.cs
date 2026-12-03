using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class OriginalDescentInvolutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution";

    private static readonly Formula Vertex = F.Id("V"), Order = F.Id("n"), Arcs = F.Id("E"),
        Labeling = SigmaLower, Ordering = Rho, Length = F.Id("k"), Index = F.Id("i"), Arc = F.Id("a"),
        V = F.Id("v");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N"))), Ints = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula Labels = Call("Fin", Order);
    private static readonly Formula LabelingType = Seq(Vertex, Sp, Equiv, Sp, Labels);
    private static readonly Formula OrderingType = Seq(Labels, Sp, Equiv, Sp, Vertex);
    private static readonly Formula ArcSet = Call("Finset", Seq(Vertex, Sp, Times, Sp, Vertex));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Last odd prefix reversal gives the descent-sign involution for every finite simple orientation.",
            "external-open-problem-resolution"),
        H("A descent-sign involution for digraph Eulerian polynomials"),
        Blocks(
            Paragraph(Text(
                "Problem 6.3 of Celano, Sieger and Spiro asks for an explicit involution on labelings of an oriented "
                + "bipartite graph. The fixed labelings must be the inverses of even sequences, and "
                + "each remaining pair must have opposite descent signs. The construction below "
                + "works for every orientation of a finite simple graph, including orders zero and one. "
                + "<https://arxiv.org/pdf/2309.07240v2#page=33> · <https://doi.org/10.5070/C65165026>")),
            Definition("is-orientation", "IsOrientation", "Simple orientation", Scope(Seq(Call("IsOrientation", Arcs), Sp, Iff, Sp, AllIn(Arc, Arcs, And(
                    Rel(Tail, Neq, Head), Seq(Neg, Sp, Group(Rel(Call("swap", Arc), InMacro, Arcs)))))), [VertexBinder, ArcsBinder]),
                "The arc set has no loops or antiparallel pairs."),
            Definition("descent-count", "descentCount", "Original directed descents", Scope(
                Rel(Descents(Labeling), Eq, Count(SetOf(Arc, Arcs, DescendsOn()))), LabelingBinders),
                "The head has smaller label than the tail. Adding one to the zero-based labels gives the labeling convention of the paper."),
            Definition("prefix-arcs", "prefixArcs", "Arcs internal to a prefix", Scope(
                Rel(Prefix(Labeling), Eq, SetOf(Arc, Arcs, Inside())), LengthBinders),
                "Both labels must be strictly below the prefix length."),
            Definition("prefix-vertices", "prefixVertices", "Vertices of a prefix", Scope(
                Rel(PrefixVertices(), Eq, SetImage(Eval(Ordering, Index), Index, Labels, Rel(Rank(Index), Lt, Length))),
                [VertexBinder, OrderBinder, Binder(Ordering, OrderingType), LengthBinder]),
                "The inverse labeling lists the vertices in increasing order of their labels."),
            Definition("induced-edges", "inducedEdges", "Induced unordered edges", Scope(
                Rel(Induced(Ordering), Eq, SetImage(Call("symPair", Tail, Head), Arc, Arcs, And(
                    Rel(Tail, InMacro, PrefixVertices()), Rel(Head, InMacro, PrefixVertices())))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, Binder(Ordering, OrderingType), LengthBinder]),
                "The image consists of unordered pairs in Sym2 V with both endpoints in the prefix."),
            Definition("is-even-sequence", "IsEvenSequence", "Even sequences", Scope(
                Rel(Call("IsEvenSequence", Arcs, Ordering), Iff, Quantify([LengthBinder],
                    ImpliesTo(Rel(D(1), Leq, Length), ImpliesTo(Rel(Length, Leq, Order),
                        Call("Even", Count(Induced(Ordering))))))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, Binder(Ordering, OrderingType)]),
                "In Definition 1.3, every positive prefix through the full order induces an even number of edges. " +
                "<https://arxiv.org/pdf/2309.07240v2#page=3>"),
            Theorem("induced-edges-card", "inducedEdges_card", "Counting unordered edges by arcs", Scope(
                Oriented(Rel(Count(Induced(Inverse(Labeling))), Eq, Count(Prefix(Labeling)))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, LabelingBinder, LengthBinder]),
                "The only possible collision between distinct arcs would be an antiparallel pair."),
            Definition("reverse-index", "reverseIndex", "Reversal of a label", Scope(
                And(Group(ImpliesTo(ReverseGuard(), Rel(Rank(ReversedIndex()), Eq, ReverseRank(Length, Index)))),
                    Group(ImpliesTo(Seq(Neg, Sp, ReverseGuard()), Rel(ReversedIndex(), Eq, Index)))),
                [OrderBinder, LengthBinder, Binder(Index, Labels)]),
                "The reverse rank is a natural number. The map is the identity on the suffix and whenever the requested length exceeds the order."),
            Definition("reverse-prefix", "reversePrefix", "Reversal of a labeling prefix", Scope(
                Rel(Reverse(Labeling), Eq, Seq(Call("reverseIndex", Length), Sp, Circ, Sp, Labeling)),
                [VertexBinder, OrderBinder, LengthBinder, LabelingBinder]),
                "The composition is the actual bijection with the reversed labels."),
            Theorem("reverse-prefix-symm-apply", "reversePrefix_symm_apply", "Reversal in inverse order", Scope(
                Rel(Eval(Inverse(Reverse(Labeling)), Index), Eq, Eval(Inverse(Labeling), ReversedIndex())),
                [VertexBinder, OrderBinder, LengthBinder, LabelingBinder, Binder(Index, Labels)]),
                "The same label reversal gives the inverse map on positions."),
            Definition("odd-prefixes", "oddPrefixes", "Odd prefix lengths", Scope(
                Rel(OddChoices(), Eq, SetOf(Length, Call("range", Seq(Order, Sp, Plus, Sp, D(1))), OddPrefix())),
                LabelingBinders),
                "The range contains zero through the full order. The empty prefix has even size."),
            Definition("last-odd-prefix", "lastOddPrefix", "Last odd prefix length", Scope(
                Rel(Last(), Eq, Call("max", Seq(OpenBrace, D(0), CloseBrace, Sp, Cup, Sp, OddChoices()))),
                LabelingBinders),
                "Adjoining zero makes the maximum defined for every labeling."),
            Theorem("mem-odd-prefixes", "mem_oddPrefixes", "The odd prefix criterion", Scope(
                Oriented(Group(Rel(Rel(Length, InMacro, OddChoices()), Iff,
                    And(Rel(D(1), Leq, Length), Rel(Length, Leq, Order),
                        Call("Odd", Count(Induced(Inverse(Labeling)))))))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, LabelingBinder, LengthBinder]),
                "For an orientation, a positive prefix is eligible exactly when its unordered edge count is odd."),
            Theorem("last-odd-prefix-reverse", "lastOddPrefix_reverse", "The chosen length survives reversal", Scope(
                Rel(Call("lastOddPrefix", Arcs, Reverse(Labeling, Last())), Eq, Last()), LabelingBinders),
                "The selected prefix and all longer prefixes retain their vertex sets. A longer eligible prefix after reversal would have been eligible before it."),
            Definition("last-odd-prefix-reversal", "lastOddPrefixReversal", "Reversal of the last odd prefix", Scope(
                Rel(Image(Labeling), Eq, Reverse(Labeling, Last())), LabelingBinders),
                "Reversing length zero gives the identity when there is no odd prefix."),
            Theorem("last-odd-prefix-reversal-involutive", "lastOddPrefixReversal_involutive", "The reversal is an involution", Scope(
                Involutive(), [VertexBinder, OrderBinder, ArcsBinder]),
                "Both applications select the same length, and reversing twice restores every label."),
            Theorem("descent-count-reverse-sum", "descentCount_reverse_sum", "Descent counts before and after reversal", Scope(
                Oriented(ImpliesTo(Rel(Length, Leq, Order), Rel(
                    Seq(Descents(Reverse(Labeling)), Sp, Plus, Sp, Descents(Labeling)), Eq,
                    Seq(Count(Prefix(Labeling)), Sp, Plus, Sp, D(2), Sp, Cdot, Sp,
                        Count(SetOf(Arc, Arcs, And(Seq(Neg, Sp, Group(Inside())), DescendsOn()))))))),
                LengthBinders),
                "Exactly one of the two labelings counts each internal arc as a descent. Each external or crossing arc keeps its descent status."),
            Theorem("descent-count-reverse-parity", "descentCount_reverse_parity", "An odd internal count reverses parity", Scope(
                Oriented(ImpliesTo(Rel(Length, Leq, Order), ImpliesTo(OddPrefix(), Parity(Reverse(Labeling))))),
                LengthBinders),
                "Reducing the descent-sum identity modulo two removes the contribution from the unchanged descents."),
            Theorem("fixed-iff-even-sequence", "fixed_iff_evenSequence", "The fixed labelings", Scope(
                Oriented(Group(FixedCriterion())), [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, LabelingBinder]),
                "The selected length is zero exactly when the inverse order is even. A positive selected length changes descent parity and therefore changes the labeling."),
            Theorem("last-odd-prefix-reversal-descent-parity", "lastOddPrefixReversal_descent_parity", "Parity at every nonfixed labeling", Scope(
                Oriented(ImpliesTo(Nonfixed(), Parity(Image(Labeling)))), LabelingBinders),
                "Every nonfixed labeling has a nonzero selected length with an odd internal arc count."),
            Theorem("sign-reversing", "sign_reversing", "Opposite descent signs", Scope(
                Oriented(ImpliesTo(Nonfixed(), Signs())), LabelingBinders),
                "Powers of minus one in the integers depend only on descent parity."),
            Theorem("problem-6-3", "problem_6_3", "The involution with the required fixed points and signs", Scope(
                Oriented(And(Involutive(), Group(Quantify([LabelingBinder], FixedCriterion())),
                    Group(Quantify([LabelingBinder], ImpliesTo(Nonfixed(), Signs()))))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder]),
                "The explicitly defined reversal is the witness. The three conclusions give involutivity, the exact fixed-point predicate on inverse labelings, and sign reversal at every nonfixed labeling."),
            Theorem("no-odd-prefix", "no_odd_prefix", "An empty choice set", Scope(
                ImpliesTo(Rel(OddChoices(), Eq, Varnothing), And(Rel(Last(), Eq, D(0)), Fixed())),
                LabelingBinders),
                "The adjoined zero is then the only candidate length."),
            Theorem("order-at-most-one", "order_at_most_one", "Orders zero and one", Scope(
                Oriented(ImpliesTo(Rel(Order, Leq, D(1)), And(Rel(Arcs, Eq, Varnothing),
                    Rel(Last(), Eq, D(0)), Fixed(), EvenInverse()))),
                [VertexBinder, OrderBinder, DecidableVertex, ArcsBinder, LabelingBinder]),
                "A loopless arc would need two distinct labels."),
            Theorem("full-reversal", "full_reversal", "An odd total arc count reverses the entire order", Scope(
                ImpliesTo(Rel(ModTwo(Count(Arcs)), Eq, D(1)),
                    And(Rel(Last(), Eq, Order), Group(Quantify([Binder(V, Vertex)],
                        Rel(Rank(Eval(Image(Labeling), V)), Eq, ReverseRank(Order, Eval(Labeling, V))))))),
                LabelingBinders),
                "The full prefix contains every arc, so an odd total count makes the full length the maximum."))));

    private static DocumentBlock Definition(string id, string name, string title, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Tail => Seq(Arc, Dot, D(1));
    private static Formula Head => Seq(Arc, Dot, D(2));
    private static Formula VertexBinder => Binder(Vertex, F.Id("Type"));
    private static Formula OrderBinder => Binder(Order, Nat);
    private static Formula ArcsBinder => Binder(Arcs, ArcSet);
    private static Formula LabelingBinder => Binder(Labeling, LabelingType);
    private static Formula LengthBinder => Binder(Length, Nat);
    private static Formula DecidableVertex => Seq(OpenBracket, Call("DecidableEq", Vertex), CloseBracket);
    private static Formula[] LabelingBinders => [VertexBinder, OrderBinder, ArcsBinder, LabelingBinder];
    private static Formula[] LengthBinders => [VertexBinder, OrderBinder, ArcsBinder, LabelingBinder, LengthBinder];

    private static Formula Scope(Formula body, Formula[] binders) => Quantify(binders, body);
    private static Formula Oriented(Formula body) => ImpliesTo(Call("IsOrientation", Arcs), body);
    private static Formula Descents(Formula f) => Call("descentCount", Arcs, f);
    private static Formula DescendsOn() => Rel(Eval(Labeling, Head), Lt, Eval(Labeling, Tail));
    private static Formula Inside() => And(Rel(Rank(Eval(Labeling, Tail)), Lt, Length),
        Rel(Rank(Eval(Labeling, Head)), Lt, Length));
    private static Formula Prefix(Formula f) => Call("prefixArcs", Arcs, f, Length);
    private static Formula PrefixVertices() => Call("prefixVertices", Ordering, Length);
    private static Formula Induced(Formula order) => Call("inducedEdges", Arcs, order, Length);
    private static Formula ReverseGuard() => And(Rel(Rank(Index), Lt, Length), Rel(Length, Leq, Order));
    private static Formula ReverseRank(Formula k, Formula i) => Seq(k, Sp, Minus, Sp, D(1), Sp, Minus, Sp, Rank(i));
    private static Formula ReversedIndex() => Call("reverseIndex", Length, Index);
    private static Formula Reverse(Formula f, Formula? k = null) => Call("reversePrefix", k ?? Length, f);
    private static Formula OddChoices() => Call("oddPrefixes", Arcs, Labeling);
    private static Formula OddPrefix() => Rel(ModTwo(Count(Prefix(Labeling))), Eq, D(1));
    private static Formula Last() => Call("lastOddPrefix", Arcs, Labeling);
    private static Formula Image(Formula f) => Call("lastOddPrefixReversal", Arcs, f);
    private static Formula Involutive() => Group(Quantify([LabelingBinder], Rel(Image(Image(Labeling)), Eq, Labeling)));
    private static Formula Fixed() => Rel(Image(Labeling), Eq, Labeling);
    private static Formula EvenInverse() => Call("IsEvenSequence", Arcs, Inverse(Labeling));
    private static Formula FixedCriterion() => Rel(Fixed(), Iff, EvenInverse());
    private static Formula Nonfixed() => Rel(Image(Labeling), Neq, Labeling);
    private static Formula Parity(Formula f) =>
        Rel(ModTwo(Descents(f)), Eq, Seq(D(1), Sp, Minus, Sp, ModTwo(Descents(Labeling))));
    private static Formula Sign(Formula f) =>
        Seq(Group(Seq(Minus, D(1), Colon, Sp, Ints)), Caret, Grp(Descents(f)));
    private static Formula Signs() => Rel(Sign(Labeling), Eq, Seq(Minus, Group(Sign(Image(Labeling)))));
    private static Formula Rank(Formula f) => Call("val", f);
    private static Formula Inverse(Formula f) => Seq(f, Caret, Grp(Minus, D(1)));
    private static Formula ModTwo(Formula f) => Call("mod", f, D(2));

    private static Formula Rel(Formula left, Formula relation, Formula right) => Seq(left, Sp, relation, Sp, right);
    private static Formula ImpliesTo(Formula hypothesis, Formula body) => Rel(hypothesis, Implies, body);
    private static Formula And(params Formula[] clauses) => Group(Join(clauses, Seq(Sp, Land, Sp)));
    private static Formula Quantify(Formula[] binders, Formula body) =>
        Seq(Forall, Sp, Join(binders, Sp), Comma, Sp, body);
    private static Formula AllIn(Formula item, Formula set, Formula body) =>
        Seq(Forall, Sp, Rel(item, InMacro, set), Comma, Sp, body);
    private static Formula SetOf(Formula item, Formula set, Formula condition) =>
        Seq(OpenBrace, Rel(item, InMacro, set), Sp, Mid, Sp, condition, CloseBrace);
    private static Formula SetImage(Formula expression, Formula item, Formula set, Formula condition) =>
        Seq(OpenBrace, expression, Sp, Mid, Sp, Rel(item, InMacro, set), Comma, Sp, condition, CloseBrace);
    private static Formula Count(Formula f) => Seq(Lvert, Sp, f, Sp, Rvert);
    private static Formula Group(Formula f) => Seq(Open, f, Close);
    private static Formula Binder(Formula name, Formula type) => Group(Seq(name, Colon, Sp, type));
    private static Formula Eval(Formula f, Formula x) => Seq(f, Group(x));
    private static Formula Call(string name, params Formula[] args) =>
        Eval(Seq(Operatorname, Grp(F.Id(name))), Join(args, Seq(Comma, Sp)));
    private static Formula Join(Formula[] items, Formula separator) =>
        Seq(items.SelectMany((item, i) => i == 0 ? new[] { item } : new[] { separator, item }).ToArray());
}
