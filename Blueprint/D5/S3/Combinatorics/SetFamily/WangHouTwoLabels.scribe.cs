using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WangHouTwoLabelsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/wanghou2024crossintersecting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Wang–Hou Problem 5.4 in native uniform multiset semantics.",
        H("The two-label product maximum"),
        Blocks(
            Describe.Lean(DescribeId.Create("wang-hou-two-label-uniformity"), DeclarationHandle.Create(Prefix + "IsKFamily"),
                H("Uniform multiset families"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For naturals k and finite families A of multisets on Fin 2, IsKFamily k A means every member has total multiplicity k."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-two-label-cross"), DeclarationHandle.Create(Prefix + "CrossIntersects"),
                H("Cross intersection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For naturals t and families A and B of multisets on Fin 2, every member of A has intersection of total multiplicity at least t with every member of B."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-two-label-multiset"), DeclarationHandle.Create(Prefix + "multisetAt"),
                H("Multiset indexed by a multiplicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For natural k and a, multisetAt k a contains a zero copies and k-a one copies, with natural subtraction. At a <= k its total multiplicity is k."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-two-label-interval"), DeclarationHandle.Create(Prefix + "intervalFamily"),
                H("Interval of multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For natural k, lo, hi, intervalFamily k lo hi is the image of the closed integer interval of natural numbers lo through hi under multisetAt k."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-two-label-equality"), DeclarationHandle.Create(Prefix + "card_product_le_and_eq_iff"),
                H("Sharp bound and all equality cases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For natural k,t with t <= k and any two uniform k-multiset families A,B on Fin 2 satisfying CrossIntersects t A B, their cardinality product is at most (k-t+1)^2. Equality holds exactly when there is a natural lo with lo+(k-t) <= k and both families equal intervalFamily k lo (lo+(k-t)). The zero counts identify the multisets; cross-intersection bounds all cross differences by k-t. The sum of the interval hull cardinalities is at most 2(k-t+1), and equality forces both hulls to be full and identical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-two-label-greatest"), DeclarationHandle.Create(Prefix + "isGreatest_card_product"),
                H("Exact two-label maximum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural k,t with t <= k, (k-t+1)^2 is the greatest element of the set of all cardinality products of cross-t-intersecting uniform k-multiset families on Fin 2. Taking both families to be the interval from zero through k-t realizes the bound."))), DescribeRole.Theorem)), []));
}
