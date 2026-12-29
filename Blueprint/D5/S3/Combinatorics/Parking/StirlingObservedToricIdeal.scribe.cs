using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingObservedToricIdealDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingObservedToricIdeal", H("Actual Stirling graph toric ideal and indispensable binomial"), Blocks(
            Paragraph(Text("The genuine polynomial map has variables indexed by actual finite arc columns and finite nonnegative matrix rows. Its monomial degrees equal the proved actual matrix degrees. Ideal-level coefficient vanishing on every divisor of the primitive monomial proves every normalized binomial generating set contains the primitive relation in one orientation. Its ordinary polynomial total degree is exactly four-m.")),
            Describe.Lean(DescribeId.Create("matrix-degree-eq-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.matrixDegree_eq_iff"),
                H("Actual monomial multidegree equals finite matrix degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual monomial multidegree equals finite matrix degree for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("monomial-map-image"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.monomialMap_image"),
                H("Genuine monomial map evaluates actual matrix columns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Genuine monomial map evaluates actual matrix columns for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binomial-kernel-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.binomial_kernel_iff"),
                H("Binomial kernel criterion for actual toric ideal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Binomial kernel criterion for actual toric ideal for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-binomial-mem"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.primitive_binomial_mem"),
                H("Primitive relation in genuine actual toric kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Primitive relation in genuine actual toric kernel for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-binomial-indispensable"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.primitive_binomial_indispensable"),
                H("Ideal-level indispensability in every normalized binomial generating set"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Ideal-level indispensability in every normalized binomial generating set for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-binomial-total-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.primitive_binomial_totalDegree"),
                H("Exact polynomial total degree four-m"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact polynomial total degree four-m for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("every-binomial-basis-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.every_binomial_basis_degree"),
                H("Every generating set contains a degree-four-m binomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every generating set contains a degree-four-m binomial for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalar-binomial-kernel"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.scalar_binomial_kernel"),
                H("Nonzero scalar preserves actual toric kernel membership"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonzero scalar preserves actual toric kernel membership for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-binomial-indispensable-up-to-scalar"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.primitive_binomial_indispensable_up_to_scalar"),
                H("Ideal-level indispensability up to nonzero scalar"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Ideal-level indispensability up to nonzero scalar for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("every-scaled-binomial-basis-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal.every_scaled_binomial_basis_degree"),
                H("Scaled binomial bases contain degree-four-m generator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scaled binomial bases contain degree-four-m generator for the genuine finite polynomial monomial presentation."))), DescribeRole.Theorem)
        )));
}
