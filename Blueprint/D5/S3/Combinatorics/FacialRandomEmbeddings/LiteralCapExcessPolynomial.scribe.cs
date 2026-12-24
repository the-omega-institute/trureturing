using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralCapExcessPolynomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact excess polynomial and monotone cap-count likelihood",
        H("Exact excess polynomial and monotone cap-count likelihood"), Blocks(
            Describe.Lean(DescribeId.Create("literal-excess-inventory"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.local_flag_excess"),
                H("The true flag inventory resolves excess and collision-free support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read the protected finite mark table. Cap flags have excess zero; noncap flags contribute 14, 8, 16, 8 at excesses zero, one, two, five. The collision-free restriction retains only the first two terms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-excess-mask-count"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.excessPolynomial_card"),
                H("Excess coefficients count original physical signed words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual cyclic two-cap gluing identity is used to identify physical total marks with a literal sum. Both physical and collision-free masks are counted exactly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-extra-cap-count"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.cap_count_polynomial"),
                H("Exact extra-cap count law on the protected original carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Partition the actual word fibre by its unpinned cap set; the powerset of a fixed cardinality yields the binomial prefactor. The coefficient formula is exact on every absolute count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-collision-class-expansion"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.classSum_eq_ratio"),
                H("The relative count likelihood decomposes into fixed collision multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Resolve the mark-three and mark-six counts; normalize by the collision-free coefficient and cancel the exact inventory powers. The summation domain depends only on total excess, not the number of noncap sites."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-increasing-count-ratio"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.actual_count_ratio_increasing"),
                H("The actual physical versus collision-free cap likelihood ratio strictly increases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The multinomial recurrence compares each collision class, and the class with one mark-three site has a strictly monotone contribution for every excess at least two. This is an exact statement across the shared count support, not an approximation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-decreasing-threshold"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_count_threshold_strict"),
                H("The normalized actual common reconstruction threshold strictly decreases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the literal fibre likelihood by the ratio of total supports gives the normalized probability likelihood. Its reciprocal one-plus transform is strictly antitone, identifying the single count threshold of the finite primal-dual decoder."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-breakpoint-identity"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_threshold_is_decoder_breakpoint"),
                H("The literal threshold is exactly the conditional minimax breakpoint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a shared count with nonzero conditional loss the two distance factors cancel. The explicit normalized integer-count ratio is the same threshold used in the original attained primal-dual minimax problem."))), DescribeRole.Theorem))));
}
