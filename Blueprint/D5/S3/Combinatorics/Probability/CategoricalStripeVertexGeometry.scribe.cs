using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalStripeVertexGeometryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalStripeVertexGeometry", H("Full-dimensional terminal stripe geometry and categorical conductor"), Blocks(
            Paragraph(Text("The final full-dimensional closed stripe chamber is now shown to have a genuine affine simplex of extreme vertices and actual full active integer row panels. Its feasible stripe witness strict on all nonconstant rows gives interior, with retained zero rows only required to satisfy their weak constant inequalities; intrinsic integer row-lattice generation gives a full real row span, a nonsingular literal row panel and compactness through an inverse image of a compact interval box. At an extreme point the active rows span, since otherwise a nonzero common annihilating direction produces a symmetric displacement through the finite slack constraints. A finite-dimensional affine-span argument using the existing Krein-Milman theorem selects the actual extreme vertex simplex. These native results compose with previously verified Cramer denominators, normalized coins and simplex height completion: the terminal large-determinant chamber theorem no longer assumes compactness, vertex witnesses, denominators, normalized heights or coin thresholds. The dimension inequality, primitive facet geometric selection and iterative descent supplying it, and small determinant branches remain separate.")),
            Describe.Lean(DescribeId.Create("stripe-interior-nonempty"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_interior_nonempty"),
                H("Strict stripe point gives interior"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite nonconstant strict stripe constraints define an open subset of the closed stripe carrier. Retained zero rows impose only their weak constant endpoint condition, including equality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("retained-zero-row-strict-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.retained_zero_row_strict_witness"),
                H("Nonvacuous retained zero row at its endpoint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A literal zero row at its lower endpoint coexists with a nonconstant row having a strictly feasible point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extreme-no-active-annihilator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_no_active_annihilator"),
                H("Extreme point has no nonzero direction annihilating its active rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite slack constraints permit a small simultaneous symmetric displacement along a common active-row null direction, contradicting extremality unless that direction is zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extreme-active-normals-span"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_active_normals_span"),
                H("Active literal stripe normals span the real ambient space"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A proper span would yield a nonzero annihilating linear functional and hence a coordinate null direction forbidden by extremality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extreme-full-active-panel"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_full_active_panel"),
                H("Extreme point supplies a nonsingular actual integer active panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full active row span admits an independent square selection of literal rows. The active endpoints provide integral right-hand sides."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripe-set-compact-of-intrinsic-rows"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripeSet_compact_of_intrinsic_rows"),
                H("Actual intrinsic row lattice implies compact stripe carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer coordinate generation yields full real row span and a full independent literal row panel. Its finite interval image is bounded inside a compact box; the continuous inverse gives a compact superset of the closed stripe set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stripe-active-vertex-simplex"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_active_vertex_simplex"),
                H("Actual affine-independent active vertex simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The compact, convex stripe carrier with a strict point has full-dimensional affine span. The existing Krein-Milman theorem and closedness of affine subspaces imply its extreme vertices span, yielding an affine-independent simplex and the full active integer equations at each vertex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-determinant-terminal-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.large_determinant_terminal_stripe"),
                H("Complete large-determinant terminal stripe grid at the sharp scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual intrinsic row generation, determinant bound, strict stripe witness and terminal dimension inequality suffice for the integer grid at the sharp numerical scale, by the composed native geometry, Cramer, coin and simplex-height results."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-capped-marginal-terminal-stripe-lift"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.actual_capped_marginal_terminal_stripe_lift"),
                H("Actual capped categorical marginal table from terminal stripe data"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The terminal grid result composes with the earlier actual finite categorical marginal chart, producing an integer table within the scaled caps and preserving every dependent literal owner marginal."))), DescribeRole.Theorem)
        )));
}
