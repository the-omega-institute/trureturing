using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusCompleteDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For nonnegative n and m with m + 6 = choose(n, 2), n is at least four. The number C(n, m) of ordinary isomorphism classes is 0, 2, 6, 11, 16, 19, 20 and 21 at orders four through eleven and 22 at every order at least twelve. The graphs can be disconnected. Other parameter pairs are outside this family.",
        H("Andres\u2013Re\u017ean at Edge Deficit Six"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-deficitsix-domain"),
                DeclarationHandle.Create(Prefix + "deficitSix_domain"),
                H("Domain of the deficit-six family"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For nonnegative integers n and m, m + 6 = choose(n, 2) holds exactly when n is at least four and m equals choose(n, 2) minus six."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-sixedgecensuscomplete"),
                DeclarationHandle.Create(Prefix + "sixEdgeCensusComplete"),
                H("Exhaustiveness of the twenty-two supports"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every nonisolated six-edge graph admitting an involution with two-element edge orbits is isomorphic to a listed witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-sixedgewitness-order-counts"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness_order_counts"),
                H("Exact support orders"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The support counts by order four through twelve are 0, 2, 4, 5, 5, 3, 1, 1 and 1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The deficit-six count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For nonnegative n and m with m + 6 = choose(n, 2), n is at least four. The number C(n, m) of ordinary isomorphism classes is 0, 2, 6, 11, 16, 19, 20 and 21 at orders four through eleven and 22 at every order at least twelve. The graphs can be disconnected. Other parameter pairs are outside this family."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-originalcount-deficitsix"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix"),
                H("Original count deficit six"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The count at twelve vertices and sixty edges is 22, and the cumulative formula holds at each admissible order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-originalcount-deficitsix-plateau"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_plateau"),
                H("Original count deficit six plateau"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The count equals 22 at every order at least twelve."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-originalcount-deficitsix-lt-22"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_lt_22"),
                H("Original count deficit six lt 22"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every admissible order below twelve the count is strictly less than 22."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuscomplete-originalcount-deficitsix-small"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_small"),
                H("Original count deficit six small"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The values at orders four through eleven are 0, 2, 6, 11, 16, 19, 20 and 21 in order."))), DescribeRole.Theorem)),
        []));
}
