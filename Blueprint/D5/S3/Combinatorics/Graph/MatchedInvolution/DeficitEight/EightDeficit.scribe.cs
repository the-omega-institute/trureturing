using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightDeficitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions. The source definition is arXiv:2611.06703v1, Section 1. Section 2.1 uses ordinary isomorphism. Problem 8.1 asks for further values, and Table 2 gives the first seven admissible orders. Complementation and isolate removal reduce the problem to weighted connected components.",
        H("Andres–Režan at Edge Deficit Eight"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-entrytype-injective"),
                DeclarationHandle.Create(Prefix + "entryType_injective"),
                H("Entry type injective"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assigning each checked entry its usable connected type is injective."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-entryweight-eq"),
                DeclarationHandle.Create(Prefix + "entryWeight_eq"),
                H("Entry weight eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The recorded weight of each entry equals the permitted multiplicity step times the edge and vertex counts of its quotient type."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-originalcount-deficiteight-via-components"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitEight_via_components"),
                H("Original count deficit eight via components"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-paper-deficit-eight"),
                DeclarationHandle.Create(Prefix + "paper_deficit_eight"),
                H("Exact all-order deficit-eight count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-originalcount-deficiteight-plateau"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitEight_plateau"),
                H("Original count deficit eight plateau"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every natural vertex order at least sixteen, the deficit-eight count is 79."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-originalcount-deficiteight-eq-79-iff"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitEight_eq_79_iff"),
                H("Original count deficit eight eq 79 iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural order n with 8 at most choose(n, 2), C(n, choose(n, 2) minus 8) equals 79 exactly when n is at least sixteen."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-deficiteight-support-histogram"),
                DeclarationHandle.Create(Prefix + "deficitEight_support_histogram"),
                H("Deficit eight support histogram"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Among support classes with eight edges and order at most sixteen, the exact-order counts are zero through order four and 1, 4, 9, 14, 17, 13, 9, 6, 3, 1, 1, 1 at orders five through sixteen."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightdeficit-eightcatalogue"),
                DeclarationHandle.Create(Prefix + "eightCatalogue"),
                H("Eight catalogue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The equivalence between the fifty-two checked entry indices and the usable connected types, with verified recorded weights."))), DescribeRole.Definition)),
        []));
}
