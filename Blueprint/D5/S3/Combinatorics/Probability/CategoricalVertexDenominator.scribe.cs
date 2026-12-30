using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalVertexDenominatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalVertexDenominator", H("Exact active vertex denominator certificates and large-determinant categorical grids"), Blocks(
            Paragraph(Text("An independent active integer row panel gives a real vertex an exact positive Cramer denominator bounded by the intrinsic full-minor maximum. Affine independence of the selected real vertices implies a nonsingular augmented matrix, and positive integral column scaling preserves its lifted ray determinant. The gcd normalization and finite maximum of the actual denominators are derived, not assumed. These exact lemmas compose the preceding primitive-facet, simplex-height and normalized coin modules into the large-determinant integer grid and actual capped categorical table, given the real affinely independent vertex simplex and verified active integer row equations. Existence of that geometric panel, primitive facet selection and coordinate completion, repeated geometric descent, and small determinant closure remain separate.")),
            Describe.Lean(DescribeId.Create("integer-cramer-denominator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.integer_cramer_denominator"),
                H("Positive Cramer denominator from an actual integer panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either sign of a nonzero integral determinant, a real solution of the active integer equations has integral numerator at the determinant's absolute value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("active-stripe-vertex-denominator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.active_stripe_vertex_denominator"),
                H("Active vertex denominator respects the full-minor bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The selected row matrix is a literal full minor, and scaling a real stripe vertex by its derived positive denominator gives exact integer stripe-grid feasibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("augmented-det-of-affine-independent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.augmented_det_of_affineIndependent"),
                H("Affine independence implies nonsingular augmented vertex matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The height-one augmented matrix has trivial kernel by the actual affine independence relation, hence its determinant is nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lifted-ray-det-ne-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.lifted_ray_det_ne_zero"),
                H("Positively scaled lifted ray panel remains nonsingular"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying every augmented real vertex by its positive integral denominator gives the integral lifted ray matrix. The determinant scales by the product of those positive denominators."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalize-denominators"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_denominators"),
                H("Exact gcd-one normalization of the ray denominators"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The gcd of the positive integral heights is a positive divisor and the exact quotient weights have gcd one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalize-bounded-denominators"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_bounded_denominators"),
                H("Derived maximum normalized denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite maximum of the quotient heights is realized, so its product with the common gcd is at most the original height cap."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-determinant-grid-from-active-vertices"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.large_determinant_grid_from_active_vertices"),
                H("Large-determinant stripe grid from verified active vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real vertex simplex with full integral active panels supplies all the ray height and normalized coin conditions of the preceding native grid conductor, at the sharp numerical scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-capped-marginal-from-active-vertices"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.actual_capped_marginal_from_active_vertices"),
                H("Actual capped categorical table from affine-independent active vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The verified active real vertex panel and literal marginal kernel give a scaled bounded integer table and exact equality of all dependent categorical marginals."))), DescribeRole.Theorem)
        )));
}
