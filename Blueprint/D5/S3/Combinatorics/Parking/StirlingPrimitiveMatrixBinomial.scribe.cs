using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingPrimitiveMatrixBinomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingPrimitiveMatrixBinomial", H("Primitive actual Stirling matrix multidegree"), Blocks(
            Paragraph(Text("Cancelling the shared arc suffix leaves relatively prime exponent vectors in the same genuine nonnegative matrix multidegree. This smaller multidegree contains exactly two points of ordinary degree four-m. A nontrivial binomial monomial multiple in this multidegree necessarily has zero common multiplier and is the displayed pair of exponents.")),
            Describe.Lean(DescribeId.Create("degree-add"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.degree_add"),
                H("Equal matrix multidegree preserved by common factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal matrix multidegree preserved by common factor for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-cancel"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.degree_cancel"),
                H("Exact common factor cancellation in matrix multidegree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact common factor cancellation in matrix multidegree for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("monomial-factorization"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.monomial_factorization"),
                H("Exact shared monomial factor decomposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact shared monomial factor decomposition for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripped-disjoint"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.stripped_disjoint"),
                H("Relatively prime stripped exponent vectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Relatively prime stripped exponent vectors for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripped-same-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.stripped_same_degree"),
                H("Exact shared matrix multidegree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact shared matrix multidegree for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripped-fibre-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.stripped_fibre_exact"),
                H("Exact two-point stripped monomial multidegree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact two-point stripped monomial multidegree for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripped-degrees"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.stripped_degrees"),
                H("Exact ordinary degree four-m of both monomials"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact ordinary degree four-m of both monomials for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("indispensable-monomial-multiple"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial.indispensable_monomial_multiple"),
                H("No nontrivial common factor yields the primitive multidegree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No nontrivial common factor yields the primitive multidegree for the actual finite nonnegative edge-flow matrix."))), DescribeRole.Theorem)
        )));
}
