using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Saturation;

internal sealed class InducedBasisRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/luczak2024strongbrandtthomasse");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula I => Call("Fin", F.Id("t"));
    private static Formula W => Call("Fin", F.Id("m"));
    private static Formula G => F.Id("G");
    private static Formula i => F.Id("i");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An induced pair of edge-maximal triangle-free graphs refutes the whole finite induced-forbidden-family characterization of the D4 class.",
        H("The finite induced basis conjecture fails relative induced heredity"),
        Blocks(
            Paragraph(Text("The source is Conjecture 5.2, Section 5.1, page 37 of Strong Brandt–Thomassé Theorems, arXiv:2406.10745v1. Definition 1.1, page 3, counts positions, including repetitions. The displayed finite-cardinal normal form chooses a natural family size t, a separate natural vertex count n(i) for every i in Fin t, and a graph F(i) on Fin n(i), before every natural ambient order m and graph G on Fin m. Every natural order is quantified, without a bound. The family size and every member's vertex count may be zero.")),
            Describe.Lean(DescribeId.Create("lpr-basis-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The whole conjecture"), StatementSource.FromAuthor(Disp(Equal(Call("claim"), ClaimBody()))),
                AssessedProvenance.FromLiterature(Source), Blocks(
                    Paragraph(Text("The family is chosen before every finite ambient graph. Maximal means maximal under edge inclusion among triangle-free graphs on this same Fin m, not maximum edge cardinality. CliqueFree G 3 is triangle-freeness. SimpleGraph supplies symmetric irreflexive adjacency, so there are no loops or parallel edges. The formula expands HasD G 4 and the induced embedding relation; Lean reuses the generic HasD definition and Mathlib's adjacency-preserving-and-reflecting embedding. Reversing the two adjacency arguments in HasD has no effect because adjacency is symmetric.")),
                    Paragraph(Text("The private theorem carrier_normal_form proves both directions of equivalence with the original statement on arbitrary finite carriers at each arbitrary universe. Choose a bijection of the finite family index set with Fin t, and independently choose a bijection of each member's carrier with Fin n(i). For an arbitrary ambient carrier W choose its finite-cardinal bijection as well. Pulling back adjacency along these bijections gives graph isomorphisms. Sequence maps correspond position by position, so repeats and their neighbor-position counts are preserved. Induced embeddings compose with the member and ambient isomorphisms in both directions. Triangle-freeness is invariant under isomorphism, and pulling back every containing triangle-free graph preserves and reflects edge inclusion, so maximality remains on the same carrier. Conversely lift each Fin carrier into the arbitrary universe and use its down equivalence. These constructions include empty index sets and zero-vertex carriers; they give the full quantified equivalence, not a restriction to small graphs.")),
                    Paragraph(Text("The sequence is a map from Fin (3j), with repetitions allowed, and its filtered index set counts positions rather than distinct vertices. An induced embedding is an injective vertex map reflecting as well as preserving adjacency. There is no order cap, connectedness assumption, nonempty forbidden-member requirement or restriction to maximal forbidden graphs. The original claim's family is finite; the induced-pair contradiction below in fact does not need that finiteness."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lpr-basis-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Literal negation of the whole conjecture"), StatementSource.FromAuthor(Disp(Not(Call("claim")))),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Label the thirteen vertices 0,1,2,3,4,a,u,b,v,c,w,x,y. The inner edges are 02,03,13,14,24. Add the cycle a-v-c-u-b-w-a, all edges from {0,1} to {a,u}, from {2,3} to {b,v}, and from {4} to {c,w}. Finally add exactly xy,xa,xb,xc,yu,yv,yw. This is K. The graph G is the induced deletion of x and y. Lean defines the edge relation from this list and checks both graphs' triangle-freeness and that every distinct nonadjacent pair has a common neighbor. Adding any missing edge thus creates a triangle, establishing edge-maximality on each graph's unchanged carrier.")),
                    Paragraph(Text("In G the six-position sequence a,v,c,u,b,w has exactly two adjacent positions at every vertex, as computed from the actual Lean definitions. It violates the j=2 clause, so G fails D4. For K use integer weights in the displayed vertex order (1,3,3,1,3,4,4,4,4,3,3,1,1). Lean recomputes that their sum is 35 and every full open neighborhood has weight 12. For any j>=1 and any length-3j sequence, double counting weighted adjacent positions gives 36j. If every vertex saw at most j positions the same sum would be at most 35j, a contradiction. This proves every positive-j sequence clause, hence D4, without importing the source's structural classification as an axiom.")),
                    Paragraph(Text("Assume any family satisfying the whole equivalence. Since K satisfies D4, every family member fails to induced-embed into K. An induced embedding into G would compose with the actual induced inclusion G into K, so every family member also fails to induced-embed into G. The reverse direction of the asserted equivalence would give D4 for G, contradicting its six-position sequence. This handles all possible families at once, including empty families and zero-vertex members; it is not a test of a proposed obstruction list.")),
                    Paragraph(Text("The failure is relative induced heredity: both graphs lie in the maximal triangle-free ambient class, yet D4 fails on its induced member G. No induced-forbidden-family characterization, finite or otherwise, can distinguish such a pair in the asserted direction. Theorem 1.2 of arXiv:2406.10745v1 classifies the positive graphs as appropriate nonempty-fiber Andrásfai or Vega blow-ups; that source theorem is unaffected and is not used as a proof dependency here. The journal text has not been independently compared, so no journal-version statement is asserted. This result does not concern Conjectures 5.3 or 5.4."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("luczak-polcyn-reiher-conjecture-5-2"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        Formula familyType = All("i", I, Call("SimpleGraph", Call("Fin", Call("n", i))));
        Formula ambient = All("m", N, All("G", Call("SimpleGraph", W),
            Imp(Leq(D(2), F.Id("m")), Imp(MaximalTriangleFree(),
                Iff(SequenceProperty(), All("i", I, Not(Embedding())))))));
        return Ex("t", N, Ex("n", Arrow(I, N), Ex("F", familyType, ambient)));
    }

    private static Formula MaximalTriangleFree()
    {
        Formula h = F.Id("H"), a = F.Id("a"), b = F.Id("b");
        Formula contained = All("a", W, All("b", W,
            Imp(Call("Adj", G, a, b), Call("Adj", h, a, b))));
        Formula containing = All("a", W, All("b", W,
            Imp(Call("Adj", h, a, b), Call("Adj", G, a, b))));
        return And(Call("CliqueFree", G, D(3)), All("H", Call("SimpleGraph", W),
            Imp(And(Call("CliqueFree", h, D(3)), contained), containing)));
    }

    private static Formula SequenceProperty()
    {
        Formula j = F.Id("j"), s = F.Id("s"), y = F.Id("y"), p = F.Id("p");
        Formula positions = Call("Fin", new Formula.Binary(D(3), FormulaBinaryOperator.Multiply, j));
        Formula adjacentPositions = Seq(OpenBrace, p, Colon, Sp, positions, Sp, Bar, Sp,
            Call("Adj", G, y, Call("s", p)), CloseBrace);
        return All("j", N, Imp(And(Leq(D(1), j), Leq(j, D(4))),
            All("s", Arrow(positions, W), Ex("y", W,
                Leq(new Formula.Binary(j, FormulaBinaryOperator.Add, D(1)), Call("card", adjacentPositions))))));
    }

    private static Formula Embedding()
    {
        Formula domain = Call("Fin", Call("n", i)), f = F.Id("f"), a = F.Id("a"), b = F.Id("b");
        return Ex("f", Arrow(domain, W), And(Call("Injective", f), All("a", domain, All("b", domain,
            Iff(Call("Adj", Call("F", i), a, b), Call("Adj", G, Call("f", a), Call("f", b)))))));
    }

    private static Formula Call(string name, params Formula[] args) => args.Length == 0
        ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
        : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Arrow(Formula a, Formula b) => Seq(Par(a), Sp, To, Sp, Par(b));
    private static Formula All(string name, Formula type, Formula body) => new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) => new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Leq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula Not(Formula a) => Seq(Neg, Sp, Par(a));
}
