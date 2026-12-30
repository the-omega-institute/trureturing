using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalPrimitiveRowCompletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalPrimitiveRowCompletion", H("Primitive row completion and genuine relative facet descent"), Blocks(
            Paragraph(Text("A primitive integral row has gcd one among its absolute coordinates, hence an actual signed integral Bezout vector. Its split linear functional has a free integer kernel of one smaller rank by the existing PID torsion-free finite-module theorem. Choosing a kernel basis and the split vector yields genuine two-sided inverse integral coordinate matrices, taking the primitive row to the first standard coordinate. The real chart of this hyperplane, the integer grid restriction, the exact projected strict point with retained weak constant rows, row-lattice generation and full-minor bound all compose into one genuine facet descent. The zero-dimensional chamber is separately solved. Existence of a suitable relative facet or terminal nonprimitive panel and the full repeated selection argument are the remaining geometric steps.")),
            Describe.Lean(DescribeId.Create("primitive-row-bezout"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_bezout"),
                H("Actual signed integral primitive-row Bezout vector"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing gcd-one ideal characterization produces an integral coefficient for each coordinate, with its original sign restored."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-row-kernel-basis"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.split_row_kernel_basis"),
                H("Split primitive kernel has the correct smaller integral rank"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The functional splits by its Bezout vector; the kernel is a free finite module over the integers of exactly one smaller rank."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-row-coordinate-completion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_coordinate_completion"),
                H("Arbitrary-rank exact unimodular row completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two actual integral square matrices are inverse on both sides and transform the primitive integer row to the first standard coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-row-grid-descent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_grid_descent"),
                H("Exact primitive-row integer facet grid descent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The prior exact facet grid equivalence no longer assumes a unimodular completion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-facet-stripe-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.real_facet_stripe_iff"),
                H("Exact real stripe restriction on the affine hyperplane"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real chart preserves all the literal closed stripe inequalities and uses the very same integral lower endpoint translation as the integer grid."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-facet-projects-strict"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.relative_facet_projects_strict"),
                H("Genuine relative facet neighborhood projects to a strict stripe witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The genuine integral inverse gives the whole real hyperplane chart; a relative open feasible neighborhood becomes an interior point. Each nonconstant projected row is strict and any retained zero row remains weak."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-relative-facet-descent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_relative_facet_descent"),
                H("One complete genuine primitive facet descent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a literal primitive supporting row and a genuine relative open neighborhood, the projected chamber has a strict feasible point, the same full-minor bound, full intrinsic row generation and exact integral grid lift at every scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-dimension-stripe-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.zero_dimension_stripe_grid"),
                H("Zero-dimensional terminal grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the zero-dimensional real chamber is feasible, its unique parameter vector yields a grid point at every nonnegative integer scale, even with weak retained constant rows."))), DescribeRole.Theorem)
        )));
}
