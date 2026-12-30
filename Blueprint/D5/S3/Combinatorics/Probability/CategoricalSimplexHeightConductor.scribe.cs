using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalSimplexHeightConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalSimplexHeightConductor", H("Exact simplex residue heights and categorical grid conductor"), Blocks(
            Paragraph(Text("Continuation of the primitive-facet positive determinant conductor proof. For integral lifted rays, an arbitrary ambient integer vector can be reduced by flooring every real coefficient, even negative coefficients. The resulting integral parallelepiped representative has nonnegative height strictly below the ray-height sum and the correct residue. A nonzero integral lifted determinant supplies ambient spanning, and a supplied normalized coin threshold completes the desired height. The actual integer stripe grid and categorical capped marginal lift are obtained natively. The sharp numerical large-determinant bound includes the coprime, equal-height and mixed-height cases. The general normalized coin theorem, the geometric vertex selection and denominator certificates, terminal geometric facet existence, small determinant cases, and complete sharpness assembly remain separate written steps.")),
            Describe.Lean(DescribeId.Create("floor-representative-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.floor_representative_exact"),
                H("Exact integral floor representative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The floor of each real ray coefficient is an integer; subtracting those multiples gives the exact half-open fractional representation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residue-height-representative"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.residue_height_representative"),
                H("Residue representative height bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every ray height is positive, and their shared divisor divides the difference between ambient input height and the integral representative height. Its height is nonnegative and strictly below the sum of the ray heights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("simplex-height-completion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.simplex_height_completion"),
                H("Exact simplex height completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The supplied coin threshold applies to the residual height by exact integral divisibility, giving an integral cone point at the desired height with nonnegative real ray coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-ray-span-of-det-ne-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.integer_ray_span_of_det_ne_zero"),
                H("Nonsingular lifted determinant supplies ambient spanning"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integral lifted ray panel has nonzero determinant, so its real inverse represents every ambient integer vector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripe-grid-simplex-height-bound-of-det"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_simplex_height_bound_of_det"),
                H("Exact determinant-grid simplex height bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All lifted rays certify their own stripe grids at their own positive heights. The completed integer cone point has the desired scale and gives an actual stripe-grid numerator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-capped-marginal-simplex-lift"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.actual_capped_marginal_simplex_lift"),
                H("Actual categorical capped table lift through the simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant-grid simplex certificate composes with the actual categorical primitive-facet lift, producing a scaled integer table within caps and with each dependent literal marginal fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-determinant-height-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.large_determinant_height_bound"),
                H("Sharp large-determinant arithmetic height comparison"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A direct polynomial inequality proves the height upper bound from the scale, dimension and determinant constraints, without division."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripe-grid-large-determinant-all-heights"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_large_determinant_all_heights"),
                H("All large-determinant simplex height cases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every permissible divisor and normalized maximum height, the sharp numerical threshold gives grid feasibility once the normalized coin threshold is supplied; the proof treats the divisor-one, normalized-maximum-one and mixed cases separately."))), DescribeRole.Theorem)
        )));
}
