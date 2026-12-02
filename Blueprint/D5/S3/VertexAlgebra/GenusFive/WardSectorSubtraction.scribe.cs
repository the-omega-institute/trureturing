using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.GenusFive;

internal sealed class WardSectorSubtractionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Subtraction of overlapping Ward sectors",
        H("Subtraction of overlapping Ward sectors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("restrict-low-exponents"),
                DeclarationHandle.Create(Module + "restrictLowExponents"),
                H("Restriction along selected seams"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let f be a multivariate polynomial over a commutative ring and k a "
                    + "finitely supported vector of natural thresholds. The restriction on a finite set S "
                    + "keeps a supported monomial of exponent d with its original coefficient exactly when "
                    + "dᵢ < kᵢ for every i in S."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("low-exponent-sum"),
                DeclarationHandle.Create(Module + "lowExponentSum"),
                H("Alternating sum of seam restrictions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite seam index type, sum the restrictions over all nonempty "
                    + "subsets S with integer weight (−1) to the power |S| + 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("low-exponent-sum-eq"),
                DeclarationHandle.Create(Module + "lowExponentSum_eq"),
                H("Exact removal of the union of low sectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The alternating sum contains exactly the supported monomials "
                    + "whose exponent is below threshold in at least one coordinate, each with its "
                    + "original coefficient. Apply finite-set inclusion–exclusion to the sets of supported "
                    + "exponents below threshold on each seam and weight each exponent by its monomial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sub-low-exponent-sum-factorization"),
                DeclarationHandle.Create(Module + "sub_lowExponentSum_factorization"),
                H("Factoring the threshold monomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the alternating sum from f. Every surviving exponent d "
                    + "satisfies dᵢ ≥ kᵢ at every seam. Shifting those exponents to d − k gives a quotient g "
                    + "such that the remainder equals the monomial of exponent k and coefficient one "
                    + "times g. The constant coefficient of g is the coefficient of f at k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coeff-substituted-remainder"),
                DeclarationHandle.Create(Module + "coeff_substituted_remainder"),
                H("Directional coefficient after substitution and a frame multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Substitute a univariate polynomial qᵢ with zero constant term at each seam "
                        + "in the remainder and multiply by an arbitrary univariate polynomial u. Write "
                        + "N = ∑ᵢ kᵢ. All coefficients of degrees less than N vanish. The coefficient at N "
                        + "is the constant coefficient of u times the product of the linear coefficients of "
                        + "qᵢ raised to kᵢ, times the original coefficient of f at k.")),
                    Paragraph(Text("Each substituted threshold factor contributes its power of X. The "
                        + "resulting coefficient at N reads the constant term after factoring out Xᴺ. "
                        + "Zero linear coefficients or a zero frame constant can make this coefficient vanish."))),
                DescribeRole.Theorem))));
}
