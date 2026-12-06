using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class DeficitSixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite simple graph can have six missing edges precisely at orders at least four.",
        H("Admissible vertex orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-six-le-choose-two-iff"),
                DeclarationHandle.Create(Prefix + "six_le_choose_two_iff"),
                H("Admissible vertex orders"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite simple graph can have six missing edges precisely at orders at least four."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-originalcount-deficitsix-stabilizes"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_stabilizes"),
                H("Stabilization of the support count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every order n at least twelve the support bound is twelve. The count with choose(n, 2) minus six edges equals the count at twelve vertices and sixty edges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-supportgraphs-six-order-ge-four"),
                DeclarationHandle.Create(Prefix + "supportGraphs_six_order_ge_four"),
                H("Support graphs six order ge four"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A six-edge support has at least four vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-originalcount-deficitsix-eq-supportcount"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_eq_supportCount"),
                H("Original count deficit six eq support count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For n at least four, the deficit-six count equals the number of ordinary isomorphism classes of graphs of order at most the smaller of n and twelve with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-sixcumulative"),
                DeclarationHandle.Create(Prefix + "sixCumulative"),
                H("Six cumulative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cumulative counts form the list 0, 2, 6, 11, 16, 19, 20, 21, 22, indexed by the order capped at twelve and reduced by four."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-deficitsix-originalcount-deficitsix-of-bounded-census"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_of_bounded_census"),
                H("Original count deficit six of bounded census"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each b from four through twelve, assume that sixCumulative b counts the ordinary isomorphism classes of graphs of order at most b with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge. This determines the deficit-six count at every order n at least four by taking b to be the smaller of n and twelve."))), DescribeRole.Theorem)),
        []));
}
