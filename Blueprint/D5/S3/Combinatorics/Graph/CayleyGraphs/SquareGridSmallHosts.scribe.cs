using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class SquareGridSmallHostsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exhaustive induced-label search rules out the order-34 degree-five host at side five and establishes the lower bound at side three.",
        H("Finite exclusions for square-grid hosts"),
        Blocks(
            Paragraph(Text("Admissible means that the connection set omits zero and is closed under negation. Embedding means an injection that preserves and reflects adjacency. Card denotes cardinality.")),
            Describe.Lean(DescribeId.Create("square-grid-representatives"),
                DeclarationHandle.Create(Prefix + "representatives"), H("Connection pairs modulo 34"),
                StatementSource.FromAuthor(Disp(RepresentativesStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each pair gives two opposite pairs of steps, together with the involution 17. The listed pairs suffice after multiplication by units and choices of sign and order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("square-grid-no-grid-embedding-order34"),
                DeclarationHandle.Create(Prefix + "no_grid_embedding_order34"), H("The order-34 exclusion"),
                StatementSource.FromAuthor(Disp(NoGridEmbeddingOrder34Statement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite abelian group of order 34 is cyclic. Transporting the connection set to the cyclic group and checking the representative connections excludes an induced grid of side five."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("square-grid-side-three-lower-bound-set"),
                DeclarationHandle.Create(Prefix + "side_three_lower_bound_set"), H("The side-three lower bound"),
                StatementSource.FromAuthor(Disp(SideThreeLowerBoundSetStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree bounds restrict the smaller hosts. Small abelian group classification and complete searches rule out every remaining connection set."))), DescribeRole.Theorem))));

    private static Formula RepresentativesStatement() =>
        Seq(F.Id("representatives"), Sp, Eq, Sp, Call("List", Seq(Open, Seq(D(1), Comma, Sp, D(3)),
            Close), Seq(Open, Seq(D(1), Comma, Sp, D(9)), Close), Seq(Open, Seq(D(1), Comma, Sp, D(7)),
            Close), Seq(Open, Seq(D(1), Comma, Sp, D(1, 3)), Close), Seq(Open, Seq(D(2), Comma, Sp,
            D(6)), Close), Seq(Open, Seq(D(2), Comma, Sp, D(1, 6)), Close), Seq(Open, Seq(D(2), Comma,
            Sp, D(1, 4)), Close), Seq(Open, Seq(D(2), Comma, Sp, D(8)), Close), Seq(Open, Seq(D(1),
            Comma, Sp, D(2)), Close), Seq(Open, Seq(D(1), Comma, Sp, D(6)), Close), Seq(Open, Seq(D(1),
            Comma, Sp, D(1, 6)), Close), Seq(Open, Seq(D(1), Comma, Sp, D(1, 4)), Close), Seq(Open,
            Seq(D(1), Comma, Sp, D(8)), Close), Seq(Open, Seq(D(1), Comma, Sp, D(1, 0)), Close),
            Seq(Open, Seq(D(1), Comma, Sp, D(4)), Close), Seq(Open, Seq(D(1), Comma, Sp, D(1, 2)),
            Close)));

    private static Formula NoGridEmbeddingOrder34Statement() =>
        All("A", F.Id("Type"), Seq(Seq(OpenBracket, Call("AddCommGroup", F.Id("A")), CloseBracket, Sp,
            OpenBracket, Call("Finite", F.Id("A")), CloseBracket), Sp, Seq(Seq(Call("card", F.Id("A")),
            Sp, Eq, Sp, D(3, 4)), Sp, Rightarrow, Sp, All("S", Call("Finset", F.Id("A")),
            Seq(Seq(Call("card", F.Id("S")), Sp, Eq, Sp, D(5)), Sp, Rightarrow, Sp,
            Seq(Call("Admissible", F.Id("S")), Sp, Rightarrow, Sp, Seq(Neg, Sp, Call("Nonempty",
            Call("Embedding", Call("Grid", D(5)), Call("Cayley", F.Id("S")))))))))));

    private static Formula SideThreeLowerBoundSetStatement() =>
        All("A", F.Id("Type"), Seq(Seq(OpenBracket, Call("AddCommGroup", F.Id("A")), CloseBracket, Sp,
            OpenBracket, Call("Finite", F.Id("A")), CloseBracket), Sp, All("S", Call("Set", F.Id("A")),
            Seq(Call("Admissible", F.Id("S")), Sp, Rightarrow, Sp, All("f", Call("Embedding",
            Call("Grid", D(3)), Call("Cayley", F.Id("S"))), Seq(D(1, 5), Sp, Le, Sp, Call("card",
            F.Id("A"))))))));


    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

}
