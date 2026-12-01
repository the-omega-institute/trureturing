using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms;

internal sealed class LinPiersonSpanningDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite point-determining target, the coefficient rows of the H-chromatic labeling sum span in every degree up to the target order. The proportion of spanning target isomorphism classes in Lin and Pierson's Question 4.2.10 tends to one, with an explicit bound on the exceptional proportion.",
        H("Spanning for Lin–Pierson H-chromatic symmetric functions"),
        Blocks(
            Theorem("exists_delete_vertex_neighborSet_injective", "Sumner's deletion theorem", DeleteVertex(),
                "Sumner proved the deletion theorem for finite simple graphs. The Lean proof selects at most one fewer separating neighborhood coordinates than vertices. Deleting a vertex outside those coordinates preserves separation."),
            Theorem("exists_induce_card_neighborSet_injective", "Induced bases of prescribed positive order", InducedOrder(),
                "Repeat deletion to reach the requested order. Induction takes place inside the induced graph on the vertices retained so far."),
            Definition("homRow", "Ordinary homomorphism row", RowDefinition(exact: false),
                "The coordinate uses natural cardinality, cast to the rational numbers, for adjacency-preserving functions whose nonempty fiber cardinalities give the multiset of parts. Natural cardinality is zero for an infinite set of functions."),
            Definition("fullRow", "Exact pullback row", RowDefinition(exact: true),
                "Equality of the pullback with the source means that the map preserves and reflects adjacency. The coordinate again uses natural cardinality cast to the rationals."),
            Theorem("span_homRow_eq_span_fullRow", "Equality of the two rational row spans", SpanEquality(),
                "Group homomorphisms by their pullback graph on the labeled source vertex set. The ordinary row is the sum of exact rows over those supergraphs. The coefficient of the source's own row is one, so descending induction recovers each exact row."),
            Definition("Spans", "Spanning in partition coordinates", SpansDefinition(),
                "The sources range over all simple graphs on the fixed labeled vertex set. The ambient space consists of all rational rows indexed by the partitions of the degree."),
            Theorem("spans_of_neighborSet_injective", "Point-determining targets span", PointDeterminingSpans(),
                "For a partition with k parts, take a point-determining induced base of order k and blow up its vertices by the individual part sizes. Its exact row has a positive entry at the chosen partition. Any fiber multiset with at most k parts that occurs must equal that partition. Descending induction on the number of parts gives all standard coordinate vectors. The empty graph supplies the degree-zero case."),
            Definition("partitionExponent", "Representative exponent vector", PartitionExponentDefinition(),
                "Pad the multiset of positive parts with as many zeros as the target order minus the number of parts, using natural subtraction. Read the entries of the multiset's chosen list representative using the finite label indices."),
            Definition("monomialScale", "Factorial scale of a monomial coefficient", MonomialScaleDefinition(),
                "The length is the number of parts, with multiplicity. The product uses the factorial of each positive part multiplicity. When the part count fits the target, the remaining factorial counts permutations of unused labels as in Eagles et al. Natural subtraction extends the definition to all orders."),
            Definition("hChromatic", "H-chromatic labeling sum", HChromaticDefinition(),
                "The homomorphism sum ranges over maps from the labeled source to the fixed target. Each map contributes one product of variables per bijective labeling of the target. Lin and Pierson define the labeling sum in Section 1. Here the vertex set is finite and the coefficients are rational."),
            Theorem("coeff_hChromatic_eq_scale_mul_homRow", "Coefficient equals the scaled fiber count",
                ChromaticCoefficient(),
                "This is the ordinary monomial coefficient formula from Eagles et al., Lemma 2 and Definition 3. A monomial of the prescribed exponent vector arises only from maps with that fiber partition. Labels can be assigned independently within each exponent class, including the class with exponent zero."),
            Definition("CoefficientSpans", "Spanning in ordinary monomial coefficients", CoefficientSpansDefinition(),
                "For each partition use the coefficient of the chosen representative monomial. One row is taken for every simple graph on the fixed labeled source."),
            Theorem("coefficientSpans_iff_spans", "Monomial coefficients and fiber rows span equivalently",
                CoefficientSpanEquivalence(),
                "The factorial scales are nonzero rational numbers. Coordinatewise multiplication therefore gives a linear automorphism carrying the homomorphism rows to the coefficient rows."),
            Theorem("coeff_hChromatic_span_eq_top", "The labeling sums span for point-determining targets",
                PointDeterminingCoefficientSpans(),
                "Apply the fiber-row theorem and the equivalence of the two spanning criteria. The degree may be any natural number at most the order of the target."),
            Definition("ClassSpans", "Spanning on unlabeled target classes", ClassSpansDefinition(),
                "Relabeling the target transports homomorphisms and preserves fiber sizes, so the degree equal to the order defines a property of the unlabeled class."),
            Theorem("classSpans_mk_iff_coefficientSpans", "The unlabeled criterion in monomial coefficients",
                ClassSpansCoefficients(),
                "On any representative of an isomorphism class the quotient criterion agrees with spanning by the labeling sum's monomial coefficients in degree equal to the order."),
            Theorem("nonspanningClass_card_le", "Finite bound on nonspanning classes", NonspanningBound(),
                "Classes whose targets have distinct open neighborhoods span. The exceptional-class bound applies at every order, with natural subtraction."),
            Theorem("one_sub_spanningProportion_bounds", "Finite bounds on the nonspanning proportion",
                NonspanningProportionBound(),
                "The complementary proportion lies between zero and one. The count bound gives the second upper bound after division by the positive class count."),
            Theorem("spanningProportion_tendsto_one", "The spanning proportion tends to one",
                Limit(SpanningProportion(), D(1)),
                "The denominator is the number of isomorphism classes of simple graphs of order n. The numerator counts the classes whose representatives satisfy the equal-order labeling-sum criterion. BurnsideBounds proves the normalized graph-count limit used here."),
            Theorem("spanningFailure_asymptotic_upper", "Asymptotic upper bound on the nonspanning proportion",
                AsymptoticUpperBound(),
                "The multiplicative correction tends to one. Asymptotic equivalence holds for the adjacent-order graph-count quotient that bounds the failure proportion."),
            Theorem("one_sub_spanningProportion_le", "Explicit bound on the nonspanning proportion",
                ExplicitUpperBound(),
                "For every order n at least 25, the failure proportion is at most four times n times (n−1) times two to the power −n. The bound uses the same uniform measure on isomorphism classes as Question 4.2.10.")),
        []));

    private static DocumentBlock Definition(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Definition);

    private static DocumentBlock Theorem(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Theorem);

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            Provenance(declaration), Blocks(Paragraph(Text(prose))), role);

    private static readonly LibraryNoteRef LinPierson =
        LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability");
    private static readonly LibraryNoteRef Sumner =
        LibraryNoteRef.Create("D5/L/GraphInvariants/sumner1973pointdetermination");
    private static readonly LibraryNoteRef Eagles =
        LibraryNoteRef.Create("D5/L/GraphInvariants/eagles2022hchromatic");

    private static AssessedProvenance Provenance(string declaration) => declaration switch
    {
        "hChromatic" => AssessedProvenance.FromLiterature(LinPierson),
        "exists_delete_vertex_neighborSet_injective" => AssessedProvenance.FromLiterature(Sumner),
        "exists_induce_card_neighborSet_injective" => AssessedProvenance.FromRepo(Sumner),
        "coeff_hChromatic_eq_scale_mul_homRow" => AssessedProvenance.FromLiterature(Eagles),
        "monomialScale" => AssessedProvenance.FromRepo(Eagles),
        "coeff_hChromatic_span_eq_top" or "classSpans_mk_iff_coefficientSpans"
            or "spanningProportion_tendsto_one" or "spanningFailure_asymptotic_upper"
            or "one_sub_spanningProportion_le" => AssessedProvenance.FromRepo(LinPierson),
        _ => AssessedProvenance.FromRepo(),
    };

    private static readonly Formula n = F.Id("n");
    private static readonly Formula m = F.Id("m");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula j = F.Id("j");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula v = F.Id("v");
    private static readonly Formula w = F.Id("w");
    private static readonly Formula s = F.Id("s");
    private static readonly Formula g = F.Id("g");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula e = F.Id("e");
    private static readonly Formula f = F.Id("f");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula HGraph = F.Id("H");
    private static readonly Formula V = F.Id("V");
    private static readonly Formula W = F.Id("W");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Rat = Seq(Mathbb, Grp(F.Id("Q")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Prev = Seq(n, Sp, Minus, Sp, D(1));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] arguments) => App(Op(name), arguments);

    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);

    private static Formula Bin(Formula left, Formula operation, Formula right) => Seq(left, Sp, operation, Sp, right);

    private static Formula EqTo(Formula left, Formula right) => Bin(left, Eq, right);

    private static Formula And(Formula left, Formula right) => Bin(left, Land, right);

    private static Formula Imp(Formula left, Formula right) => Bin(left, Longrightarrow, right);

    private static Formula TypeOf(Formula term, Formula type) => Bin(term, Colon, type);

    private static Formula All(Formula binder, Formula body) => Seq(Forall, Sp, binder, Comma, Sp, body);

    private static Formula Some(Formula binder, Formula body) => Seq(Exists, Sp, binder, Comma, Sp, body);

    private static Formula Parens(Formula formula) => Seq(Open, formula, Close);

    private static Formula SetOf(Formula element, Formula condition) =>
        Seq(OpenBrace, Sp, element, Sp, Mid, Sp, condition, Sp, CloseBrace);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Over(Formula numerator, Formula denominator) => Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Pow(Formula basis, Formula exponent) => Seq(basis, Caret, Grp(exponent));

    private static Formula Fin(Formula order) => Call("Fin", order);

    private static Formula Graphs(Formula vertices) => Call("SimpleGraph", vertices);

    private static Formula NumGraphs(Formula order) => Call("graphCount", order);

    private static Formula Classes(Formula order) => Call("GraphClass", order);

    private static Formula OnTypes(Formula types, Formula body) => All(TypeOf(types, Op("Type")), body);

    private static Formula AtOrder(Formula body) => All(TypeOf(n, Nat), body);

    private static Formula PointDetermining(Formula graph) => Call("PointDetermining", graph);

    private static Formula Induce(Formula graph, Formula vertices) => Call("induce", graph, vertices);

    private static Formula ClassOf(Formula representative) => Seq(OpenBracket, representative, CloseBracket);

    private static Formula DeleteVertex() =>
        OnTypes(V, All(TypeOf(G, Graphs(V)),
            Imp(And(And(Call("Finite", V), Call("Nonempty", V)), PointDetermining(G)),
                Some(TypeOf(v, V), PointDetermining(Induce(G, SetOf(TypeOf(w, V), Bin(w, Neq, v))))))));

    private static Formula InducedOrder()
    {
        Formula hypothesis = And(And(Call("Finite", V), PointDetermining(G)),
            And(Bin(D(0), Lt, k), Bin(k, Leq, Card(V))));
        return OnTypes(V, All(TypeOf(G, Graphs(V)), All(TypeOf(k, Nat),
            Imp(hypothesis, Some(TypeOf(s, Call("Finset", V)),
                And(EqTo(Card(s), k), PointDetermining(Induce(G, s))))))));
    }

    private static Formula RowDefinition(bool exact)
    {
        Formula pullback = Call("comap", HGraph, f);
        Formula graphCondition = exact ? EqTo(pullback, G) : Bin(G, Leq, pullback);
        Formula row = Call(exact ? "fullRow" : "homRow", HGraph, G, n, p);
        Formula maps = SetOf(TypeOf(f, Bin(V, To, W)),
            And(graphCondition, EqTo(Call("fiberSizes", f), Call("parts", p))));
        Formula count = Call("natCard", maps);
        return OnTypes(Seq(V, Comma, Sp, W), All(TypeOf(HGraph, Graphs(W)), All(TypeOf(G, Graphs(V)),
            AtOrder(Imp(Call("Finite", V), All(TypeOf(p, Call("Partition", n)), EqTo(row, count)))))));
    }

    private static Formula RowSpan(string row, Formula vertices) =>
        App(Seq(Op("span"), Underscore, Grp(Rat)),
            SetOf(Call(row, HGraph, G, n), TypeOf(G, Graphs(vertices))));

    private static Formula SpanEquality() =>
        OnTypes(Seq(V, Comma, Sp, W), All(TypeOf(HGraph, Graphs(W)),
            AtOrder(Imp(And(Call("Finite", V), Call("Finite", W)),
                EqTo(RowSpan("homRow", V), RowSpan("fullRow", V))))));

    private static Formula SpansDefinition() =>
        OnTypes(W, All(TypeOf(HGraph, Graphs(W)),
            AtOrder(Bin(Call("Spans", HGraph, n), Iff,
                EqTo(RowSpan("homRow", Fin(n)), Pow(Rat, Call("Partition", n)))))));

    private static Formula PointDeterminingSpans() =>
        OnTypes(W, All(TypeOf(HGraph, Graphs(W)), AtOrder(
            Imp(And(And(Call("Finite", W), PointDetermining(HGraph)), Bin(n, Leq, Card(W))),
                Call("Spans", HGraph, n)))));

    private static Formula WithFiniteTarget(Formula body) =>
        OnTypes(W, Imp(Call("Finite", W), All(TypeOf(HGraph, Graphs(W)), AtOrder(body))));

    private static Formula TargetOrder() => Card(W);

    private static Formula DegreeBound(Formula order) => Bin(n, Leq, order);

    private static Formula Partition() => Call("Partition", n);

    private static Formula SourceGraph() => TypeOf(G, Graphs(Fin(n)));

    private static Formula Exponents(Formula order) => Call("partitionExponent", order, p);

    private static Formula Scale(Formula order) => Call("monomialScale", order, p);

    private static Formula Chromatic() => Call("hChromatic", HGraph, G);

    private static Formula Coefficient() => Call("coeff", Chromatic(), Exponents(TargetOrder()));

    private static Formula CoefficientSpans() => Call("CoefficientSpans", HGraph, n);

    private static Formula PartitionExponentDefinition()
    {
        Formula zeros = Call("replicate", Bin(m, Minus, Call("length", p)), D(0));
        Formula paddedParts = Bin(zeros, Plus, Call("parts", p));
        return AtOrder(All(TypeOf(m, Nat), Imp(DegreeBound(m), All(TypeOf(p, Partition()),
            All(TypeOf(i, Fin(m)), EqTo(App(Exponents(m), i), Call("get", Call("toList", paddedParts), i)))))));
    }

    private static Formula MonomialScaleDefinition()
    {
        Formula unusedFactorial = Seq(Parens(Bin(m, Minus, Call("length", p))), Bang);
        Formula multiplicityFactorial = Seq(Call("multiplicity", j, p), Bang);
        Formula product = Seq(Prod, Underscore, Grp(Bin(j, InMacro, Call("support", p))),
            Sp, multiplicityFactorial);
        return AtOrder(All(TypeOf(m, Nat), All(TypeOf(p, Partition()),
            EqTo(Scale(m), Bin(unusedFactorial, Cdot, product)))));
    }

    private static Formula HChromaticDefinition()
    {
        Formula hom = TypeOf(f, Call("Hom", G, HGraph));
        Formula labeling = Bin(e, InMacro, Call("Equiv", W, Fin(TargetOrder())));
        Formula vertex = Bin(v, InMacro, Fin(n));
        Formula variable = Seq(F.Id("x"), Underscore, Grp(App(e, App(f, v))));
        Formula labelingSum = Seq(Sum, Underscore, Grp(hom), Sp, Sum, Underscore, Grp(labeling), Sp,
            Prod, Underscore, Grp(vertex), Sp, variable);
        return WithFiniteTarget(All(SourceGraph(), EqTo(Chromatic(), labelingSum)));
    }

    private static Formula ChromaticCoefficient() =>
        WithFiniteTarget(Imp(DegreeBound(TargetOrder()), All(SourceGraph(), All(TypeOf(p, Partition()),
            EqTo(Coefficient(), Bin(Scale(TargetOrder()), Cdot, Call("homRow", HGraph, G, n, p)))))));

    private static Formula CoefficientSpansDefinition()
    {
        Formula row = Seq(Parens(Coefficient()), Underscore, Grp(Bin(p, InMacro, Partition())));
        Formula span = App(Seq(Op("span"), Underscore, Grp(Rat)), SetOf(row, SourceGraph()));
        return WithFiniteTarget(Imp(DegreeBound(TargetOrder()),
            Parens(Bin(CoefficientSpans(), Iff, EqTo(span, Pow(Rat, Partition()))))));
    }

    private static Formula CoefficientSpanEquivalence() =>
        WithFiniteTarget(Imp(DegreeBound(TargetOrder()),
            Parens(Bin(CoefficientSpans(), Iff, Call("Spans", HGraph, n)))));

    private static Formula PointDeterminingCoefficientSpans() =>
        WithFiniteTarget(Imp(And(PointDetermining(HGraph), DegreeBound(TargetOrder())), CoefficientSpans()));

    private static Formula AdjacentUpperCount() => Bin(Parens(Prev), Cdot, NumGraphs(Prev));

    private static Formula Failures(Formula property) =>
        SetOf(TypeOf(g, Classes(n)), Seq(Neg, Sp, property));

    private static Formula Limit(Formula body, Formula value) =>
        EqTo(Seq(Lim, Underscore, Grp(Bin(n, To, Infty)), Sp, body), value);

    private static Formula Proportion(Formula property) => Call("classProportion", property);

    private static Formula SpanningProportion() => Proportion(Call("ClassSpans", n));

    private static Formula FailureProportion() => Bin(D(1), Minus, SpanningProportion());

    private static Formula ClassSpansDefinition() =>
        AtOrder(All(TypeOf(HGraph, Graphs(Fin(n))),
            Bin(Call("ClassSpans", n, ClassOf(HGraph)), Iff, CoefficientSpans())));

    private static Formula ClassSpansCoefficients() =>
        AtOrder(All(TypeOf(HGraph, Graphs(Fin(n))),
            Bin(Call("ClassSpans", n, ClassOf(HGraph)), Iff, CoefficientSpans())));

    private static Formula NonspanningBound() =>
        AtOrder(Bin(Card(Failures(Call("ClassSpans", n, g))), Leq, AdjacentUpperCount()));

    private static Formula NonspanningProportionBound()
    {
        Formula upperBound = App(Min, D(1), Over(AdjacentUpperCount(), NumGraphs(n)));
        return AtOrder(And(Bin(D(0), Leq, FailureProportion()), Bin(FailureProportion(), Leq, upperBound)));
    }

    private static Formula LeadingTerm(Formula exponent) =>
        Bin(Bin(n, Cdot, Parens(Prev)), Cdot, Pow(Parens(Over(D(1), D(2))), exponent));

    private static Formula AsymptoticUpperBound()
    {
        Formula correction = F.Id("c");
        Formula cutoff = F.Id("N");
        Formula largeOrders = Some(TypeOf(cutoff, Nat), AtOrder(Imp(Bin(cutoff, Leq, n),
            Bin(FailureProportion(), Leq, Bin(App(correction, n), Cdot, LeadingTerm(Prev))))));
        return Some(TypeOf(correction, Bin(Nat, To, Real)),
            And(Limit(App(correction, n), D(1)), Parens(largeOrders)));
    }

    private static Formula ExplicitUpperBound() =>
        AtOrder(Imp(Bin(D(2, 5), Leq, n), Bin(FailureProportion(), Leq, Bin(D(4), Cdot, LeadingTerm(n)))));
}
