using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class SquareGridAffineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An induced square grid of side at least four in an admissible Cayley graph of degree four requires a host order at least the vertex count plus twice the side length.",
        H("The lower bound in degree four"),
        Blocks(
            Paragraph(Text("Admissible means that the connection set omits zero and is closed under negation. Embedding means an injection that preserves and reflects adjacency. Card denotes cardinality.")),
            Describe.Lean(DescribeId.Create("square-grid-card-ge-of-degree-four"),
                DeclarationHandle.Create(Prefix + "card_ge_of_degree_four"), H("Host order in the degree-four case"),
                StatementSource.FromAuthor(Disp(CardGeOfDegreeFourStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For degree-four hosts at sides at least four, an interior grid vertex uses every neighbor of its image. Squares and common-neighbor constraints force affine labels. The box of coordinate differences admits no kernel relation except the origin and possible corners. An injective square or tilted rectangle yields the bound."))), DescribeRole.Theorem))));

    private static Formula CardGeOfDegreeFourStatement() =>
        All("A", F.Id("Type"), Seq(Seq(OpenBracket, Call("AddCommGroup", F.Id("A")), CloseBracket, Sp,
            OpenBracket, Call("Fintype", F.Id("A")), CloseBracket), Sp, All("r", Nat(), Seq(Seq(D(4),
            Sp, Le, Sp, F.Id("r")), Sp, Rightarrow, Sp, All("S", Call("Finset", F.Id("A")),
            Seq(Call("Admissible", F.Id("S")), Sp, Rightarrow, Sp, Seq(Seq(Call("card", F.Id("S")), Sp,
            Eq, Sp, D(4)), Sp, Rightarrow, Sp, All("f", Call("Embedding", Call("Grid", F.Id("r")),
            Call("Cayley", F.Id("S"))), Seq(Seq(F.Id("r"), Open, F.Id("r"), Sp, Plus, Sp, D(2), Close),
            Sp, Le, Sp, Call("card", F.Id("A")))))))))));

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

}
