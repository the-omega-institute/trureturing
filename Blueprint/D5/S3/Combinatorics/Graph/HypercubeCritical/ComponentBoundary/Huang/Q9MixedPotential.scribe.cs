using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9MixedPotentialDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Potential bounds for signed triangle fillings",
        H("Mixed facets of the nine-cube"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-mixed-column-two-core"),
                DeclarationHandle.Create(Module + ".mixed_column_two_core"),
                H("Two core axes give a potential difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two mixed facets of a sorted triangle with two core axes "
                    + "carry opposite coefficients. Their pairing is the difference "
                    + "of the potential values on the two actual mixed masks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-mixed-potential-budget"),
                DeclarationHandle.Create(Module + ".weighted_mixed_potential_bound"),
                H("The potential gives a filling budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Adjunction moves the signed lower boundary to the potential. "
                    + "A two-sided bound on each allowed triangle column bounds the "
                    + "pairing by the costs of the occupied triangles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-heptagon-potential-obstruction"),
                DeclarationHandle.Create(Module + ".heptagon_two_triangle_obstruction"),
                H("One heptagon chart needs three triangles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The contact triangles determine the mixed residual. "
                    + "A fixed integer potential pairs with that residual to give three. "
                    + "The verified column bounds require at least three zero-contact "
                    + "triangles and rule out the chart's budget of two."))),
                DescribeRole.Theorem)),
        []));
}
