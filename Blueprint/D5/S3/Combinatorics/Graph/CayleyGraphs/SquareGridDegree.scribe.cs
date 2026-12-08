using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class SquareGridDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting edges leaving an induced square grid restricts the order and degree of a regular host.",
        H("Degree bounds for square-grid hosts"),
        Blocks(
            Paragraph(Text("Grid is the Cartesian product of a path with itself. Embedding means an injection that preserves and reflects adjacency. Regular means every vertex has the indicated degree, and card denotes cardinality. Admissible means that the connection set omits zero and is closed under negation.")),
            Describe.Lean(DescribeId.Create("square-grid-grid"),
                DeclarationHandle.Create(Prefix + "grid"), H("Square grid"),
                StatementSource.FromAuthor(Disp(GridStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertices are pairs of positions on the path, and an edge changes exactly one coordinate along that path."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("square-grid-boundarydarts"),
                DeclarationHandle.Create(Prefix + "boundaryDarts"), H("Darts leaving a vertex set"),
                StatementSource.FromAuthor(Disp(BoundaryDartsStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A dart is selected when its first vertex is in the set and its second vertex is outside."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("square-grid-cayley-regular"),
                DeclarationHandle.Create(Prefix + "cayley_regular"), H("Regularity of an admissible Cayley graph"),
                StatementSource.FromAuthor(Disp(CayleyRegularStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Translating the finite symmetric connection set by a vertex gives its neighbor set. The exclusion of zero ensures there are no loops."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("square-grid-small-regular-host"),
                DeclarationHandle.Create(Prefix + "small_regular_host"), H("Small regular hosts at side at least five"),
                StatementSource.FromAuthor(Disp(SmallRegularHostStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the host order falls below the product of the side length and the side length plus two, the host has degree four or the side, order and degree are respectively 5, 34 and 5."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("square-grid-small-regular-host-three"),
                DeclarationHandle.Create(Prefix + "small_regular_host_three"), H("Small regular hosts at side three"),
                StatementSource.FromAuthor(Disp(SmallRegularHostThreeStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Below order 15 the options are orders 12 and 13 with degree four, or order 14 with degree from four through six."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("square-grid-small-regular-host-four"),
                DeclarationHandle.Create(Prefix + "small_regular_host_four"), H("Small regular hosts at side four"),
                StatementSource.FromAuthor(Disp(SmallRegularHostFourStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Below order 24 the host has order at least 20 and degree four. The handshaking identity excludes order 23 with degree five."))), DescribeRole.Theorem))));

    private static Formula GridStatement() =>
        All("r", Nat(), Seq(Call("Grid", F.Id("r")), Sp, Eq, Sp, Call("BoxProduct", Call("Path",
            F.Id("r")), Call("Path", F.Id("r")))));

    private static Formula BoundaryDartsStatement() =>
        All("V", F.Id("Type"), Seq(Seq(OpenBracket, Call("Fintype", F.Id("V")), CloseBracket), Sp,
            All("H", Call("SimpleGraph", F.Id("V")), Seq(Seq(OpenBracket, Call("DecidableAdjacency",
            F.Id("H")), CloseBracket), Sp, All("S", Call("Finset", F.Id("V")),
            Seq(Call("boundaryDarts", F.Id("H"), F.Id("S")), Sp, Eq, Sp, Call("OutgoingDarts",
            F.Id("H"), F.Id("S"))))))));

    private static Formula CayleyRegularStatement() =>
        All("A", F.Id("Type"), Seq(Seq(OpenBracket, Call("AddCommGroup", F.Id("A")), CloseBracket, Sp,
            OpenBracket, Call("Fintype", F.Id("A")), CloseBracket), Sp, All("S", Call("Finset",
            F.Id("A")), Seq(Call("Admissible", F.Id("S")), Sp, Rightarrow, Sp, Call("Regular",
            Call("Cayley", F.Id("S")), Call("card", F.Id("S")))))));

    private static Formula SmallRegularHostStatement() =>
        All("r", Nat(), Seq(Seq(D(5), Sp, Le, Sp, F.Id("r")), Sp, Rightarrow, Sp, All("V",
            F.Id("Type"), Seq(Seq(OpenBracket, Call("Fintype", F.Id("V")), CloseBracket), Sp, All("H",
            Call("SimpleGraph", F.Id("V")), All("d", Nat(), All("f", Call("Embedding", Call("Grid",
            F.Id("r")), F.Id("H")), Seq(Call("Regular", F.Id("H"), F.Id("d")), Sp, Rightarrow, Sp,
            Seq(Seq(Call("card", F.Id("V")), Sp, Lt, Sp, Seq(F.Id("r"), Open, F.Id("r"), Sp, Plus, Sp,
            D(2), Close)), Sp, Rightarrow, Sp, Seq(Seq(F.Id("d"), Sp, Eq, Sp, D(4)), Sp, Lor, Sp,
            Seq(Open, Seq(Seq(F.Id("r"), Sp, Eq, Sp, D(5)), Sp, Land, Sp, Seq(Call("card", F.Id("V")),
            Sp, Eq, Sp, D(3, 4)), Sp, Land, Sp, Seq(F.Id("d"), Sp, Eq, Sp, D(5))), Close)))))))))));

    private static Formula SmallRegularHostThreeStatement() =>
        All("V", F.Id("Type"), Seq(Seq(OpenBracket, Call("Fintype", F.Id("V")), CloseBracket), Sp,
            All("H", Call("SimpleGraph", F.Id("V")), All("d", Nat(), All("f", Call("Embedding",
            Call("Grid", D(3)), F.Id("H")), Seq(Call("Regular", F.Id("H"), F.Id("d")), Sp, Rightarrow,
            Sp, Seq(Seq(Call("card", F.Id("V")), Sp, Lt, Sp, D(1, 5)), Sp, Rightarrow, Sp,
            Seq(Seq(Open, Seq(Seq(Call("card", F.Id("V")), Sp, Eq, Sp, D(1, 2)), Sp, Land, Sp,
            Seq(F.Id("d"), Sp, Eq, Sp, D(4))), Close), Sp, Lor, Sp, Seq(Open, Seq(Seq(Call("card",
            F.Id("V")), Sp, Eq, Sp, D(1, 3)), Sp, Land, Sp, Seq(F.Id("d"), Sp, Eq, Sp, D(4))), Close),
            Sp, Lor, Sp, Seq(Open, Seq(Seq(Call("card", F.Id("V")), Sp, Eq, Sp, D(1, 4)), Sp, Land, Sp,
            Seq(D(4), Sp, Le, Sp, F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Le, Sp, D(6))),
            Close)))))))));

    private static Formula SmallRegularHostFourStatement() =>
        All("V", F.Id("Type"), Seq(Seq(OpenBracket, Call("Fintype", F.Id("V")), CloseBracket), Sp,
            All("H", Call("SimpleGraph", F.Id("V")), All("d", Nat(), All("f", Call("Embedding",
            Call("Grid", D(4)), F.Id("H")), Seq(Call("Regular", F.Id("H"), F.Id("d")), Sp, Rightarrow,
            Sp, Seq(Seq(Call("card", F.Id("V")), Sp, Lt, Sp, D(2, 4)), Sp, Rightarrow, Sp, Seq(Seq(D(2,
            0), Sp, Le, Sp, Call("card", F.Id("V"))), Sp, Land, Sp, Seq(F.Id("d"), Sp, Eq, Sp,
            D(4))))))))));

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

}
