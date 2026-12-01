using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WangHouProductRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/wanghou2024crossintersecting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Wang–Hou Problem 5.4 in native uniform multiset semantics.",
        H("Refutation of the proposed inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("wang-hou-product-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Proposed universal product bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every positive n and 1 <= t <= k, take any two finite families of multisets on Fin n, each member of total multiplicity k. If every cross pair has multiset intersection cardinality at least t, the product of the family cardinalities is at most choose(n+k-t-1,k-t)^2. Coincident and empty families are permitted."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-product-refutation"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation using the classic core family"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("This is the negation of claim. The proof uses the Meagher–Purdy G(1) family for k=t+2: a core of t+2 distinct labels, the full core, and every multiset obtained by deleting one core label and adding one copy of a different label. Its size is 1+(t+2)(n-1), and any cross pair shares at least t distinct core labels. When t+2 <= n < 2t+2 it exceeds the star-square bound. For n=7, k=5, t=3 the product is 961 and the proposed upper bound is 784. The earlier construction receives explicit credit. The general maximum remains open here."))), DescribeRole.Theorem)), []));
}
