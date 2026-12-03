using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning;

internal sealed class GraphClassesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cloning a marked vertex bounds the number of unlabeled simple graphs with false twins. These finite bounds give conditional limits for properties that hold on every point-determining graph.",
        H("Graph classes and false-twin bounds"),
        Blocks(
            Definition("HasFalseTwins", "False twins", FalseTwinsDefinition(),
                "False twins are distinct vertices with equal open neighborhoods. In a simple graph they are nonadjacent."),
            Theorem("hasFalseTwins_iff", "False twins are invariant under isomorphism", FalseTwinsInvariant(),
                "An isomorphism transports the pair and its neighborhood tests in both directions."),
            Definition("cloneRoot", "Cloning a marked vertex", CloneRootDefinition(),
                "The new vertex is the added point of the option type. The projection sends it to the root and leaves the old vertices as they were."),
            Theorem("cloneRoot_hasFalseTwins", "The root and its clone are false twins", CloneHasTwins(),
                "Their pullback neighborhoods coincide because both vertices project to the root."),
            Definition("cloneRootIso", "Cloning carries rooted isomorphisms to isomorphisms", CloneRootIso(),
                "The lift sends the added vertex to the added vertex and applies the given isomorphism to old vertices. The root condition makes the projections commute."),
            Definition("cloneFin", "Cloning on a standard vertex set", CloneFinDefinition(),
                "The equivalence renumbers the option vertex set by the next finite ordinal."),
            Theorem("exists_cloneFin_iso", "Every false-twin graph is a clone up to isomorphism", ExistsClone(),
                "Delete one of the twins and mark the other. Reintroducing the deleted point as a clone restores all adjacencies up to relabeling."),
            Definition("graphIsoSetoid", "Graph isomorphism relation", GraphIsoRelation(rooted: false),
                "The graphs share the labeled vertex set of the indicated order."),
            Definition("rootedGraphIsoSetoid", "Root-preserving isomorphism relation", GraphIsoRelation(rooted: true),
                "The isomorphism must send the first marked vertex to the second."),
            Definition("GraphClass", "Unlabeled graph classes", QuotientDefinition(rooted: false),
                "The quotient contains one element per simple graph isomorphism class."),
            Definition("RootedGraphClass", "Rooted graph classes", QuotientDefinition(rooted: true),
                "The quotient contains one element per rooted isomorphism class."),
            Definition("ClassHasFalseTwins", "False twins on an isomorphism class", ClassHasTwinsDefinition(),
                "The property descends to the quotient by invariance under graph isomorphism."),
            Definition("FalseTwinClass", "Classes containing false twins", FalseTwinClassDefinition(),
                "This subtype selects the unlabeled classes that have a false-twin pair."),
            Definition("cloneClass", "Cloning on rooted classes", CloneClassDefinition(),
                "Root-preserving isomorphisms lift to the cloned graphs, so the construction descends to the rooted quotient."),
            Theorem("cloneClass_surjective", "Cloning exhausts the false-twin classes", ClassMapSurjective("cloneClass"),
                "Delete a member of a false-twin pair in a representative to obtain a rooted preimage."),
            Definition("rootRepresentative", "Choose a root in a representative", RootRepresentativeDefinition(),
                "Use the chosen labeled representative of the graph class and mark the supplied vertex."),
            Theorem("rootRepresentative_surjective", "Representative and root exhaust the rooted classes",
                ClassMapSurjective("rootRepresentative"),
                "Pull the root back along an isomorphism from the chosen representative."),
            Definition("graphCount", "Unlabeled graph count", GraphCountDefinition(),
                "This is the cardinality of the finite graph-isomorphism quotient. The edgeless graph gives a class at each order."),
            Theorem("falseTwinClass_card_le", "Successor-order false-twin bound", FalseTwinBound(successor: true),
                "The two surjections bound the number of false-twin classes by the number of choices of a smaller class and one of its labeled vertices."),
            Theorem("falseTwinClass_card_le_all", "False-twin bound at every order", FalseTwinBound(successor: false),
                "Subtraction in an order is natural subtraction. At order zero there are no false twins."),
            Theorem("exceptionalClass_card_le", "Bound for classes failing a property", ExceptionalBound(),
                "If the property holds on every class without false twins, each failure defines a class in the false-twin subtype."),
            Definition("normalizedGraphCount", "Normalized graph count", NormalizedCountDefinition(),
                "The denominator is the number of labeled simple graphs of that order."),
            Theorem("adjacentGraphCount_ratio", "Adjacent graph-count ratio", AdjacentRatio(),
                "Successive factorials contribute n + 1 and successive edge exponents differ by n."),
            Theorem("adjacentGraphCount_ratio_tendsto_zero", "Limit of the adjacent-order ratio",
                Imp(EnumerationHypothesis(), Limit(AdjacentQuotient(n), D(0))),
                "Under convergence of the normalized counts to one, the normalized ratio tends to one. The polynomial times the geometric factor tends to zero."),
            Definition("classProportion", "Proportion of classes satisfying a property", ProportionDefinition(),
                "Divide the number of satisfying classes by the number of graph classes of that order, using real division."),
            Theorem("failureProportion_tendsto_zero", "Failure proportion under the enumeration limit",
                GenericLimit(success: false),
                "The failure proportion is squeezed between zero and the adjacent-order ratio."),
            Theorem("classProportion_add_compl", "Complementary class proportions sum to one",
                ComplementaryProportions(),
                "The classes satisfying the property and the classes satisfying its complement partition the finite graph-class space. Its cardinality is positive at every order."),
            Theorem("successProportion_tendsto_one", "Success proportion under the enumeration limit",
                GenericLimit(success: true),
                "The two complementary proportions sum to one.")),
        []));

    private static DocumentBlock Definition(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Definition);

    private static DocumentBlock Theorem(string declaration, string title, Formula formula, string prose) =>
        Node(declaration, title, formula, prose, DescribeRole.Theorem);

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static readonly Formula n = F.Id("n");
    private static readonly Formula v = F.Id("v");
    private static readonly Formula w = F.Id("w");
    private static readonly Formula s = F.Id("s");
    private static readonly Formula r = F.Id("r");
    private static readonly Formula g = F.Id("g");
    private static readonly Formula h = F.Id("h");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula e = F.Id("e");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula HGraph = F.Id("H");
    private static readonly Formula V = F.Id("V");
    private static readonly Formula W = F.Id("W");
    private static readonly Formula P = F.Id("P");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Next = Seq(n, Sp, Plus, Sp, D(1));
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

    private static Formula Pair(Formula left, Formula right) => Seq(Open, left, Comma, Sp, right, Close);

    private static Formula SetOf(Formula element, Formula condition) =>
        Seq(OpenBrace, Sp, element, Sp, Mid, Sp, condition, Sp, CloseBrace);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Over(Formula numerator, Formula denominator) => Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Pow(Formula basis, Formula exponent) => Seq(basis, Caret, Grp(exponent));

    private static Formula Fin(Formula order) => Call("Fin", order);

    private static Formula Graphs(Formula vertices) => Call("SimpleGraph", vertices);

    private static Formula NumGraphs(Formula order) => Call("graphCount", order);

    private static Formula Normalized(Formula order) => Call("normalizedGraphCount", order);

    private static Formula Classes(Formula order) => Call("GraphClass", order);

    private static Formula RootedClasses(Formula order) => Call("RootedGraphClass", order);

    private static Formula FalseTwinClasses(Formula order) => Call("FalseTwinClass", order);

    private static Formula OnTypes(Formula types, Formula body) => All(TypeOf(types, Op("Type")), body);

    private static Formula AtOrder(Formula body) => All(TypeOf(n, Nat), body);

    private static Formula Adj(Formula graph, Formula a, Formula b) => Call("Adj", graph, a, b);

    private static Formula Iso(Formula left, Formula right) => Call("GraphIso", left, right);

    private static Formula ClassOf(Formula representative) => Seq(OpenBracket, representative, CloseBracket);

    private static Formula HasTwins(Formula graph) => Call("HasFalseTwins", graph);

    private static Formula Clone(Formula graph, Formula root) => Call("cloneRoot", graph, root);

    private static Formula FalseTwinsDefinition() =>
        OnTypes(V, All(TypeOf(G, Graphs(V)), Bin(HasTwins(G), Iff,
            Parens(Some(TypeOf(Seq(v, Comma, Sp, w), V),
                And(Bin(v, Neq, w), Parens(All(TypeOf(s, V), Bin(Adj(G, v, s), Iff, Adj(G, w, s))))))))));

    private static Formula FalseTwinsInvariant() =>
        OnTypes(Seq(V, Comma, Sp, W), All(TypeOf(G, Graphs(V)), All(TypeOf(HGraph, Graphs(W)),
            All(TypeOf(e, Iso(G, HGraph)), Bin(HasTwins(G), Iff, HasTwins(HGraph))))));

    private static Formula WithRoot(Formula body) =>
        OnTypes(V, All(TypeOf(G, Graphs(V)), All(TypeOf(r, V), body)));

    private static Formula CloneRootDefinition() =>
        WithRoot(EqTo(TypeOf(Clone(G, r), Graphs(Call("Option", V))),
            Call("comap", G, Call("getD", r))));

    private static Formula CloneHasTwins() => WithRoot(HasTwins(Clone(G, r)));

    private static Formula CloneRootIso() =>
        OnTypes(Seq(V, Comma, Sp, W), All(TypeOf(G, Graphs(V)), All(TypeOf(HGraph, Graphs(W)),
            All(TypeOf(r, V), All(TypeOf(s, W), All(TypeOf(e, Iso(G, HGraph)),
                Imp(EqTo(App(e, r), s),
                    TypeOf(Call("cloneRootIso", e), Iso(Clone(G, r), Clone(HGraph, s))))))))));

    private static Formula RootedGraphs(Formula order) => Bin(Graphs(Fin(order)), Times, Fin(order));

    private static Formula First(Formula pair) => Call("fst", pair);

    private static Formula Second(Formula pair) => Call("snd", pair);

    private static Formula CloneFinDefinition() =>
        AtOrder(All(TypeOf(p, RootedGraphs(n)),
            EqTo(TypeOf(Call("cloneFin", p), Graphs(Fin(Next))),
                Call("comap", Clone(First(p), Second(p)), Call("finSuccEquiv", n)))));

    private static Formula ExistsClone() =>
        AtOrder(All(TypeOf(HGraph, Graphs(Fin(Next))),
            Imp(HasTwins(HGraph), Some(TypeOf(p, RootedGraphs(n)),
                Call("Nonempty", Iso(Call("cloneFin", p), HGraph))))));

    private static Formula GraphIsoRelation(bool rooted)
    {
        Formula elements = rooted ? RootedGraphs(n) : Graphs(Fin(n));
        Formula relation = Call(rooted ? "rootedGraphIsoSetoid" : "graphIsoSetoid", n, g, h);
        Formula related = rooted
            ? Parens(Some(TypeOf(e, Iso(First(g), First(h))), EqTo(App(e, Second(g)), Second(h))))
            : Call("Nonempty", Iso(g, h));
        return AtOrder(All(TypeOf(Seq(g, Comma, Sp, h), elements), Bin(relation, Iff, related)));
    }

    private static Formula QuotientDefinition(bool rooted) =>
        AtOrder(EqTo(rooted ? RootedClasses(n) : Classes(n),
            Call("Quotient", Call(rooted ? "rootedGraphIsoSetoid" : "graphIsoSetoid", n))));

    private static Formula ClassHasTwins(Formula graphClass) => Call("ClassHasFalseTwins", graphClass);

    private static Formula ClassHasTwinsDefinition() =>
        AtOrder(All(TypeOf(G, Graphs(Fin(n))), Bin(ClassHasTwins(ClassOf(G)), Iff, HasTwins(G))));

    private static Formula FalseTwinClassDefinition() =>
        AtOrder(EqTo(FalseTwinClasses(n), SetOf(TypeOf(g, Classes(n)), ClassHasTwins(g))));

    private static Formula CloneClassDefinition() =>
        AtOrder(All(TypeOf(p, RootedGraphs(n)),
            EqTo(Call("val", Call("cloneClass", n, ClassOf(p))), ClassOf(Call("cloneFin", p)))));

    private static Formula ClassMapSurjective(string map) => AtOrder(Call("Surjective", Call(map, n)));

    private static Formula RootRepresentativeDefinition() =>
        AtOrder(All(TypeOf(g, Classes(n)), All(TypeOf(r, Fin(n)),
            EqTo(Call("rootRepresentative", n, Pair(g, r)), ClassOf(Pair(Call("out", g), r))))));

    private static Formula GraphCountDefinition() => AtOrder(EqTo(NumGraphs(n), Card(Classes(n))));

    private static Formula FalseTwinBound(bool successor)
    {
        Formula targetOrder = successor ? Next : n;
        Formula sourceOrder = successor ? n : Parens(Prev);
        return AtOrder(Bin(Card(FalseTwinClasses(targetOrder)), Leq,
            Bin(sourceOrder, Cdot, NumGraphs(successor ? n : Prev))));
    }

    private static Formula PropertyFamilyBody(Formula body) =>
        All(TypeOf(P, Parens(Seq(Forall, Sp, TypeOf(n, Nat), Comma, Sp, Bin(Classes(n), To, Op("Prop"))))), body);

    private static Formula PropertyOnPointDetermining() =>
        Parens(AtOrder(All(TypeOf(g, Classes(n)), Imp(Seq(Neg, Sp, ClassHasTwins(g)), App(P, n, g)))));

    private static Formula WithProperty(Formula body) => PropertyFamilyBody(Imp(PropertyOnPointDetermining(), body));

    private static Formula AdjacentUpperCount() => Bin(Parens(Prev), Cdot, NumGraphs(Prev));

    private static Formula Failures(Formula property) =>
        SetOf(TypeOf(g, Classes(n)), Seq(Neg, Sp, property));

    private static Formula ExceptionalBound() =>
        WithProperty(AtOrder(Bin(Card(Failures(App(P, n, g))), Leq, AdjacentUpperCount())));

    private static Formula EdgeExponent() => Call("choose", n, D(2));

    private static Formula NormalizedCountDefinition() =>
        AtOrder(EqTo(Normalized(n), Over(Bin(NumGraphs(n), Cdot, Seq(n, Bang)), Pow(D(2), EdgeExponent()))));

    private static Formula AdjacentQuotient(Formula order) =>
        Over(Bin(order, Cdot, NumGraphs(order)), NumGraphs(Seq(order, Sp, Plus, Sp, D(1))));

    private static Formula AdjacentRatio() =>
        AtOrder(EqTo(AdjacentQuotient(n),
            Bin(Seq(n, Parens(Next), Pow(Parens(Over(D(1), D(2))), n)), Cdot,
                Over(Normalized(n), Normalized(Next)))));

    private static Formula Limit(Formula body, Formula value) =>
        EqTo(Seq(Lim, Underscore, Grp(Bin(n, To, Infty)), Sp, body), value);

    private static Formula EnumerationHypothesis() => Limit(Normalized(n), D(1));

    private static Formula Proportion(Formula property) => Call("classProportion", property);

    private static Formula ProportionDefinition() =>
        AtOrder(All(TypeOf(P, Bin(Classes(n), To, Op("Prop"))), EqTo(Proportion(P),
            Over(Card(SetOf(TypeOf(g, Classes(n)), App(P, g))), NumGraphs(n)))));

    private static Formula GenericLimit(bool success)
    {
        Formula property = success ? App(P, n) :
            Seq(LambdaLower, Sp, TypeOf(g, Classes(n)), Comma, Sp, Neg, Sp, App(P, n, g));
        return WithProperty(Imp(EnumerationHypothesis(), Limit(Proportion(property), success ? D(1) : D(0))));
    }

    private static Formula ComplementaryProportions() =>
        AtOrder(All(TypeOf(P, Bin(Classes(n), To, Op("Prop"))),
            EqTo(Bin(Proportion(P), Plus,
                Proportion(Seq(LambdaLower, Sp, TypeOf(g, Classes(n)), Comma, Sp, Neg, Sp, App(P, g)))),
                D(1))));
}
