using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms;

internal sealed class PointDeterminingBlowupDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A blowup replaces each base vertex with an independent block. When all blocks are inhabited and the base has distinct open neighborhoods, every fiber of a full homomorphism lies within one block.",
        H("Full homomorphisms from point-determining blowups"),
        Blocks(
            Definition("blowup", "blowup", "Blowup by block sizes", BlowupDefinition(),
                "The vertex set consists of pairs of a base vertex and an element of its block. The pullback along the first projection makes adjacency depend only on the two base vertices. The definition permits empty blocks."),
            Definition("fiber-sizes", "fiberSizes", "Nonempty fiber sizes", FiberSizesDefinition(),
                "Each image vertex contributes one part. Equal fiber cardinalities appear with multiplicity."),
            Theorem("eq-block-of-image-eq", "eq_block_of_image_eq", "Fibers refine the blocks", BlockRefinement(),
                "Gessel and Li describe the inhabited blocks as the equal-open-neighborhood classes in the proof of Theorem 2.2. A full homomorphism puts equal images in the same neighborhood class. A surjective projection and point determination identify their block index."),
            Theorem("blowup-fiber-sizes", "blowup_fiberSizes", "Image size and the equality case", ImageSize(),
                "Every block is inhabited. Each used target vertex has a unique block index, giving a surjection from the image onto the base. Equal cardinalities make it bijective and recover the prescribed multiset of sizes."),
            Theorem("blowup-fiber-sizes-pos", "blowup_fiberSizes_pos", "An induced embedding realizes the prescribed sizes", PositiveCount(),
                "Compose the first projection with the induced embedding. Pulling back the target recovers the blowup, and the image fibers are exactly the inhabited blocks. This construction uses the embedding and positive block sizes independently of point determination.")),
        []));

    private static DocumentBlock Definition(string id, string declaration, string title, Formula formula, string prose) =>
        Node(id, declaration, title, formula, prose, DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula, string prose) =>
        Node(id, declaration, title, formula, prose, DescribeRole.Theorem);

    private static DocumentBlock Node(string id, string declaration, string title, Formula formula, string prose,
        DescribeRole role) => Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
        H(title), StatementSource.FromAuthor(Disp(formula)),
        declaration is "blowup" or "eq_block_of_image_eq"
            ? AssessedProvenance.FromRepo(PointDeterminingGraphs)
            : AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);

    private static readonly LibraryNoteRef PointDeterminingGraphs =
        LibraryNoteRef.Create("D5/L/GraphInvariants/gesselli2011pointdetermining");

    private static readonly Formula Index = F.Id("I");
    private static readonly Formula Source = F.Id("X");
    private static readonly Formula Target = F.Id("W");
    private static readonly Formula BaseGraph = F.Id("G");
    private static readonly Formula TargetGraph = F.Id("H");
    private static readonly Formula Sizes = F.Id("m");
    private static readonly Formula Map = F.Id("f");
    private static readonly Formula Projection = F.Id("p");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula w = F.Id("w");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula y = F.Id("y");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula BlockVertices = Seq(
        Sigma, Underscore, Grp(i, Sp, InMacro, Sp, Index), Sp, Call("Fin", App(Sizes, i)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) => App(Op(name), arguments);

    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula TypeOf(Formula term, Formula type) => Seq(term, Sp, Colon, Sp, type);
    private static Formula Arrow(Formula domain, Formula codomain) => Seq(domain, Sp, To, Sp, codomain);
    private static Formula All(Formula binder, Formula body) => Seq(Forall, Sp, binder, Comma, Sp, body);
    private static Formula Types(params Formula[] names) => TypeOf(List(names), Op("Type"));
    private static Formula Graph(Formula graph, Formula vertices) => TypeOf(graph, Call("SimpleGraph", vertices));
    private static Formula List(params Formula[] terms)
    {
        List<Formula> items = [];
        foreach (Formula term in terms)
        {
            if (items.Count > 0)
                items.AddRange([Comma, Sp]);
            items.Add(term);
        }
        return Seq([.. items]);
    }

    private static Formula EqTo(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);
    private static Formula Imp(Formula hypothesis, Formula conclusion) => Seq(hypothesis, Sp, Longrightarrow, Sp, conclusion);
    private static Formula Parens(Formula formula) => Seq(Open, formula, Close);
    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);
    private static Formula SetOf(Formula value, Formula condition) =>
        Seq(OpenBrace, Sp, value, Sp, Mid, Sp, condition, Sp, CloseBrace);
    private static Formula MultisetOf(Formula value, Formula condition) =>
        Seq(OpenBrace, OpenBrace, Sp, value, Sp, Mid, Sp, condition, Sp, CloseBrace, CloseBrace);
    private static Formula Pullback(Formula graph, Formula map) => Call("comap", graph, map);
    private static Formula Blowup() => Call("blowup", BaseGraph, Sizes);
    private static Formula FiberSizes() => Call("fiberSizes", Map);
    private static Formula PrescribedSizes() => MultisetOf(App(Sizes, i), Seq(i, Sp, InMacro, Sp, Index));
    private static Formula Full() => EqTo(Pullback(TargetGraph, Map), Blowup());
    private static Formula PositiveSizes() =>
        Parens(All(Seq(i, Sp, InMacro, Sp, Index), Seq(D(0), Sp, Lt, Sp, App(Sizes, i))));

    private static Formula BlowupDefinition() =>
        All(Types(Index), All(Graph(BaseGraph, Index), All(TypeOf(Sizes, Arrow(Index, Nat)),
            EqTo(TypeOf(Blowup(), Call("SimpleGraph", BlockVertices)), Pullback(BaseGraph, Op("fst"))))));

    private static Formula FiberSizesDefinition() =>
        All(Types(Source, Target), Imp(Call("Finite", Source), All(TypeOf(Map, Arrow(Source, Target)),
            EqTo(FiberSizes(), MultisetOf(
                Card(SetOf(Seq(x, Sp, InMacro, Sp, Source), EqTo(App(Map, x), w))),
                Seq(w, Sp, InMacro, Sp, Call("im", Map)))))));

    private static Formula BlockRefinement() =>
        All(Types(Source, Index, Target), All(List(Graph(BaseGraph, Index), Graph(TargetGraph, Target)),
            All(List(TypeOf(Projection, Arrow(Source, Index)), TypeOf(Map, Arrow(Source, Target))),
                All(Seq(x, Comma, y, Sp, InMacro, Sp, Source),
                    Imp(Seq(Call("Surjective", Projection), Sp, Land, Sp, Call("PointDetermining", BaseGraph),
                            Sp, Land, Sp, EqTo(Pullback(TargetGraph, Map), Pullback(BaseGraph, Projection)),
                            Sp, Land, Sp, EqTo(App(Map, x), App(Map, y))),
                        EqTo(App(Projection, x), App(Projection, y)))))));

    private static Formula ImageSize()
    {
        Formula image = Card(Call("im", Map));
        Formula blocks = Card(Index);
        return All(Types(Index, Target), All(List(Graph(BaseGraph, Index), Graph(TargetGraph, Target)),
            All(List(TypeOf(Sizes, Arrow(Index, Nat)), TypeOf(Map, Arrow(BlockVertices, Target))),
                Imp(Seq(Call("Finite", Index), Sp, Land, Sp, PositiveSizes(), Sp, Land, Sp,
                        Call("PointDetermining", BaseGraph), Sp, Land, Sp, Full()),
                    Seq(blocks, Sp, Leq, Sp, image, Sp, Land, Sp,
                        Parens(Imp(EqTo(image, blocks), EqTo(FiberSizes(), PrescribedSizes()))))))));
    }

    private static Formula PositiveCount()
    {
        Formula embedding = F.Id("e");
        return All(Types(Index, Target), All(List(Graph(BaseGraph, Index), Graph(TargetGraph, Target)),
            All(List(TypeOf(Sizes, Arrow(Index, Nat)),
                    TypeOf(embedding, Call("IndEmb", BaseGraph, TargetGraph))),
                Imp(Seq(Call("Finite", Index), Sp, Land, Sp, Call("Finite", Target), Sp, Land, Sp, PositiveSizes()),
                    Seq(D(0), Sp, Lt, Sp, Card(SetOf(TypeOf(Map, Arrow(BlockVertices, Target)),
                        Seq(Full(), Sp, Land, Sp, EqTo(FiberSizes(), PrescribedSizes())))))))));
    }
}
