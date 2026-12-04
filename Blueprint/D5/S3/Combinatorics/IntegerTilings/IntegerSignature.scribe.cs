using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class IntegerSignatureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/IntegerSignature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer tiling criterion by difference valuations.",
        H("An integer tiling criterion by difference valuations"),
        Blocks(
            Describe.Lean(DescribeId.Create("mem-integer-signature"), DeclarationHandle.Create(Module + ".mem_integerSignature"),
                H("Mem integersignature"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector occurs in the integer signature exactly when it is the vector of prime exponents of an absolute difference of distinct tile points."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gcd-int-cast"), DeclarationHandle.Create(Module + ".gcd_intCast"),
                H("Gcd intcast"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero modulus N, reducing an integer modulo N preserves the gcd of its absolute value with N."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pullback-complement"), DeclarationHandle.Create(Module + ".pullback_complement"),
                H("Pullback complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A bijective cyclic addition map gives each integer a unique tile point whose difference from it reduces to the cyclic complement."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-tiles-iff-accepted"), DeclarationHandle.Create(Module + ".integer_tiles_iff_accepted"),
                H("Integer tiles iff accepted"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an integer set with more than one point, tiling is equivalent to the compressed graph's independence number times the tile cardinality equaling the graph order. In the forward direction enlarge a supported period so every occurring depth lies below its height. In the reverse direction use a modulus with each prime exponent one above its greatest occurring depth."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-tiles-iff-canonical-factorization"), DeclarationHandle.Create(Module + ".integer_tiles_iff_canonical_factorization"),
                H("Integer tiles iff canonical factorization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an integer set with more than one point, tiling is equivalent to a cyclic addition factorization at the period whose prime exponents are one greater than the maximal occurring difference valuations."))), DescribeRole.Theorem))));
}
