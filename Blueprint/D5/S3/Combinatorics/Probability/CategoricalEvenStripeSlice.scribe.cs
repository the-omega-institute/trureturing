using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalEvenStripeSliceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalEvenStripeSlice", H("Exact even-scale grid in a two-dimensional stripe slice"), Blocks(
            Paragraph(Text("This module provides a reusable lattice slice argument for the small-determinant cases of Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575). A pair of literal feasible stripe points brackets a chosen integral scaled first coordinate. For even scales, a row involving the remaining coordinate with coefficient plus or minus two and even fixed-coordinate coefficient has integral lower and upper bounds on the remaining scaled coordinate. Its floor simultaneously satisfies every such literal row, while rows depending only on the fixed coordinate remain exact. A separate elementary interval lemma ensures an integral grid numerator in any distinct rational-third endpoints at scales at least three.")),
            Describe.Lean(DescribeId.Create("thirds-interval-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalEvenStripeSlice.thirds_interval_grid"),
                H("Grid point between distinct integer thirds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive scale at least three, the scaled interval between distinct integer thirds has width at least one and the ceiling of its lower endpoint is an integral point inside it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-scale-two-dim-slice-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalEvenStripeSlice.even_scale_two_dim_slice_grid"),
                H("Exact even-scale rounding in the actual fixed-coordinate slice"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Interpolate two actual feasible stripe points at the prescribed scaled first coordinate. The even scale and even fixed-coordinate coefficients make all nonconstant second-coordinate bounds integral. Round the remaining scaled real coordinate down, retaining both scaled inequalities of every actual row. The resulting integer point has exactly the chosen first coordinate."))), DescribeRole.Theorem)
        )));
}
