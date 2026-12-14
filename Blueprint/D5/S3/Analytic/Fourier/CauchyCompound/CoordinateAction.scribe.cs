using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class CoordinateActionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded coordinate actions on complex product L².",
        H("Bounded coordinate actions on complex product L²"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-cube-pure-l2"),
                DeclarationHandle.Create(Prefix + "pure"),
                H("Simple products in complex product L²"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The pointwise product of scalar L² representatives defines a cube L² vector. Fubini "
                    + "applied to the product of squared norms proves square integrability."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cauchy-cube-pure-dense"),
                DeclarationHandle.Create(Prefix + "denseSpan_pure"),
                H("Simple products have dense linear span"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A vector orthogonal to all simple products integrates to zero on every measurable "
                    + "rectangle. Those rectangles generate the product σ-algebra and are closed under "
                    + "intersections. The vector measure with the orthogonal vector as its density therefore "
                    + "vanishes, so the vector is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-norm"),
                DeclarationHandle.Create(Prefix + "norm_act_le"),
                H("A coordinate action is bounded by the scalar operator norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Split the measure-preserving product into one scalar coordinate and the remaining "
                    + "coordinates. On the section graph, integrate the squared scalar norm inequality by "
                    + "Fubini. The graph contains every simple product in its input projection, so the bounded "
                    + "linear action extends by density."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-pure"),
                DeclarationHandle.Create(Prefix + "act_pure"),
                H("The action on a simple product replaces one factor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For fixed remaining coordinates, the section is a scalar multiple of its one-coordinate "
                    + "factor. Complex linearity preserves that scalar and applies the operator to the chosen "
                    + "factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-composition"),
                DeclarationHandle.Create(Prefix + "act_mul"),
                H("Same-coordinate actions compose"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two compositions agree on every simple product by successive replacement in the "
                    + "same slot. Their boundedness extends the equality to the entire product space."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-commutation"),
                DeclarationHandle.Create(Prefix + "act_commute"),
                H("Distinct-coordinate actions commute"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On a simple product, updates in distinct slots commute. The dense linear span then "
                    + "gives equality of the two bounded compositions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-selected-product"),
                DeclarationHandle.Create(Prefix + "actOn_pure"),
                H("Selected actions apply their operators to the selected factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The commuting product over a finite set of slots acts on a simple product by applying "
                    + "the assigned operator at each selected slot."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-coordinate-action-permutation"),
                DeclarationHandle.Create(Prefix + "permuteLp_act"),
                H("Permutations transport coordinate actions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Pullback along the inverse coordinate permutation sends a simple product to the product "
                    + "with the factors permuted. An action in slot j is carried to the action in the image of "
                    + "j, with equality as bounded operators."))),
                DescribeRole.Theorem))));
}
