using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticBlockMinorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Block determinant factorization and least-exponent estimates.", "evidence-not-specified-by-formal-manifest"),
        H("Block determinant factorization and least-exponent estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-det-blockdiagonal-minor-eq-zero"),
                DeclarationHandle.Create(Module + ".det_blockDiagonal_minor_eq_zero"), H("Unbalanced block minors vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A determinant with unequal row and column counts in some block is zero, since every permutation has a factor outside a diagonal block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-det-blockdiagonal-scaled-minor"),
                DeclarationHandle.Create(Module + ".det_blockDiagonal_scaled_minor"), H("Balanced block factorization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In common block order, the balanced determinant factors into the determinants within the blocks and the selected row scalars."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-sum-prefix-le-orderembedding"),
                DeclarationHandle.Create(Module + ".sum_prefix_le_orderEmbedding"), H("Prefix minimizes monotone costs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a nondecreasing finite cost sequence the sum on an initial interval is at most the sum on every equally sized increasing selection."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-min-edge-exponent"),
                DeclarationHandle.Create(Module + ".min_edge_exponent"), H("The least edge contribution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The initial interval telescopes to the difference between the edge score at zero and at its length. This is the minimum over all equally sized row selections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-cauchy-binet"),
                DeclarationHandle.Create(Module + ".cauchy_binet"), H("Cauchy-Binet for ordered subsets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The determinant of a rectangular matrix product is the sum indexed by increasing intermediate embeddings of the product of the corresponding two minors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-coeff-mul-at-or-below"),
                DeclarationHandle.Create(Module + ".coeff_mul_at_or_below"), H("Product coefficient at the lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Given lower exponent bounds on both factors, the product vanishes below the sum of the bounds and its coefficient at that sum is the product of the two coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-prod-at-or-below"),
                DeclarationHandle.Create(Module + ".prod_at_or_below"), H("Finite product lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of the individual bounds is a lower bound on the exponents of the product. The coefficient at that bound factors and can be zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-minor-mul-cauchy-binet"),
                DeclarationHandle.Create(Module + ".minor_mul_cauchy_binet"), H("Cauchy-Binet with outer restrictions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Restricting the outer rows and columns of a product gives the sum over all increasing intermediate embeddings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-blockminors-scaled-block-minor-coeff"),
                DeclarationHandle.Create(Module + ".scaled_block_minor_coeff"), H("Coefficient of a balanced scaled block minor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At the sum of the edge scalings and child exponent bounds the coefficient is the product of the child coefficients, with vanishing below that exponent."))),
                DescribeRole.Theorem))));
}
