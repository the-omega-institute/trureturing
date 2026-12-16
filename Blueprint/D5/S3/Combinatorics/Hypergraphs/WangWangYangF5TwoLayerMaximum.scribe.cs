using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class WangWangYangF5TwoLayerMaximumDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.two_layer_maximum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/wangwangyang2026generalizedtriangle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On n vertices with n at least six, the greatest total for two layers avoiding exactly-two-color F5 is n choose 3.",
        H("The sharp two-layer bound for F5"),
        Blocks(
            Paragraph(Text("For each natural number "), Math(F.Id("n")), Text(", let "),
                Math(FeasibleTotals(F.Id("n"))),
                Text(" be the set of sums of the two edge counts over all pairs of 3-uniform layers on Fin n "
                    + "whose colored sum avoids an injective F5 using exactly two colors.")),
            Describe.Lean(DescribeId.Create("wang-wang-yang-f5-two-layer-maximum"),
                DeclarationHandle.Create(Declaration), H("Maximum total for two layers"),
                StatementSource.FromAuthor(Disp(Maximum())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The complete layer at index 0 and the empty layer at index 1 attain the total. "
                    + "Every available edge copy in that family has color 0."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Reduction to the union of the layers"), Blocks(
                Paragraph(Text(
                    "Let U be the union of the two edge sets. A support edge is unused if it lies in no injective F5 in U. "
                    + "A triple is missing if it lies outside U. By fixedSupportMaximum, the colored total is at most "
                    + "the size of U plus the number of unused edges. The bound follows once the unused count "
                    + "is at most the missing count, since the support and missing triples partition all triples.")))),
            new DocumentBlock.Section(H("The incidence count in six vertices"), Blocks(
                Paragraph(Text(
                    "Fix six vertices T and count pairs of ambient unused and missing triples contained in T "
                    + "whose intersection has size one. For a triple anchor, its nine neighbors are a grid. "
                    + "The rows are the three vertices of the anchor and the columns are the three pairs of its complement in T. "
                    + "A cell is the union of its row vertex and column pair.")),
                Paragraph(Text(
                    "If the anchor is unused, at most one cell per column belongs to the support. "
                    + "Two support cells in that column share the complementary pair, and the anchor supplies the third edge of an injective F5. "
                    + "Thus each unused anchor has at least six missing neighbors.")),
                Paragraph(Text(
                    "For a missing anchor, label the columns xy, xz, yz and cycle the rows. "
                    + "For each row, take its xy and xz cells together with the yz cell in the next row. "
                    + "The first two cells share the row vertex and x, while the third joins y and z to the distinct next row vertex. "
                    + "These three triples form an injective F5 if present in the support. "
                    + "The three blocks partition the grid, and each has at most two unused triples. "
                    + "There are at most six unused neighbors of a missing anchor. Counting incidences by each endpoint "
                    + "and dividing by six bounds the local unused count by the local missing count.")))),
            new DocumentBlock.Section(H("Averaging over six-sets"), Blocks(
                Paragraph(Text(
                    "Sum the local comparison over all six-element sets. The two families counted locally are restrictions "
                    + "of the ambient unused and missing families. Each ambient triple appears in exactly (n minus 3) choose 3 "
                    + "of the six-sets. This factor is positive for n at least six and cancels, giving the comparison for U.")))))));

    private static Formula FeasibleTotals(Formula n) => Seq(F.Id("S"), Underscore, Grp(n));

    private static Formula Maximum()
    {
        var n = F.Id("n");
        var m = F.Id("m");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var values = FeasibleTotals(n);
        var bound = Call("choose", n, D(3));
        var attained = Seq(bound, Sp, InMacro, Sp, values);
        var upperBound = Seq(Forall, Sp, m, Sp, InMacro, Sp, values, Comma, Sp, m, Sp, Leq, Sp, bound);
        return Seq(Forall, Sp, n, Colon, Sp, nat, Comma, Sp, D(6), Sp, Leq, Sp, n, Sp, Implies, Sp,
            Left, Open, attained, Sp, Land, Sp, Left, Open, upperBound, Right, Close, Right, Close);
    }
}
