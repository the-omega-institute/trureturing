using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class SevenCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact counts for the path and the attached-leaf tree on seven vertices.",
        H("The four order-seven homomorphism counts"),
        Blocks(
            Paragraph(Text("The target B has branching numbers 27, 9 and 81. Its four depth classes contain 1, 27, 243 and 19683 vertices.")),
            Describe.Lean(DescribeId.Create("hoffman-london-b-card"),
                DeclarationHandle.Create(Module + "b_card"),
                H("The order of the branching tree"), StatementSource.FromAuthor(Disp(Eq(Call("card", F.Id("BVertex")), D(1, 9, 9, 5, 4)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the sizes of the four depth classes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-b-neighbor-card"),
                DeclarationHandle.Create(Module + "b_neighbor_card"),
                H("Neighbors by depth"), StatementSource.FromAuthor(Disp(NeighborCount())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In depth order, the rows of the neighbor matrix are (0, 27, 0, 0), (1, 0, 9, 0), (0, 1, 0, 81) and (0, 0, 1, 0). Each nonroot vertex has a unique parent."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-path-seven-b"),
                DeclarationHandle.Create(Module + "hom_path_seven_b"),
                H("Path into the branching tree"), StatementSource.FromAuthor(Disp(Count(Call("pathGraph", D(7)), F.Id("B"), D(1, 3, 9, 5, 3, 5, 1, 0, 5, 2, 2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the depth-class neighbor matrix six times to the all-ones vector. Weight the resulting entries by the class sizes and sum over the root image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-b"),
                DeclarationHandle.Create(Module + "hom_attached_leaf_b"),
                H("Attached-leaf tree into the branching tree"), StatementSource.FromAuthor(Disp(Count(F.Id("attachedLeaf"), F.Id("B"), D(1, 3, 9, 5, 3, 2, 4, 3, 7, 0, 8)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply the depth-class counts for arms of lengths two, three and one before summing over the root image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-path-seven-p4"),
                DeclarationHandle.Create(Module + "hom_path_seven_p4"),
                H("Path into the four-vertex path"), StatementSource.FromAuthor(Disp(Count(Call("pathGraph", D(7)), Call("pathGraph", D(4)), D(6, 8)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each endpoint has one interior neighbor, and each interior vertex has one endpoint neighbor and one interior neighbor. Both classes have size two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-p4"),
                DeclarationHandle.Create(Module + "hom_attached_leaf_p4"),
                H("Attached-leaf tree into the four-vertex path"), StatementSource.FromAuthor(Disp(Count(F.Id("attachedLeaf"), Call("pathGraph", D(4)), D(7, 2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the same two-class matrix to compute the three arm counts and sum their products over the two root-image classes."))),
                DescribeRole.Theorem)
        )));

    private static Formula NeighborCount()
    {
        var v = F.Id("v");
        var d = F.Id("d");
        var w = F.Id("w");
        var neighbors = Seq(OpenBrace, w, Colon, Sp, Call("neighborSet", F.Id("B"), v), Sp,
            Mid, Sp, Eq(Call("depth", w), d), CloseBrace);
        var count = Eq(Call("card", neighbors), Call("Q", Call("depth", v), d));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("v"), F.Id("BVertex"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("d"), Call("Fin", D(4)), count));
    }

    private static Formula Count(Formula source, Formula target, Formula count) =>
        Eq(Call("homCount", source, target), count);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
