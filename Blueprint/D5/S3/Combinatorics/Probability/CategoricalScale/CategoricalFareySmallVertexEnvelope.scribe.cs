using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFareySmallVertexEnvelopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareySmallVertexEnvelope", H("Improved vertex denominators from the actual nonprimitive stripe presentation"), Blocks(
            Paragraph(Text("This producer keeps the actual minimal retained nonprimitive stripe rows and derives a full affine simplex of integral grid lifts with improved bounded heights. The denominator estimates use the original integer equations, not an abstract enumeration of possible vertex heights. The higher terminal dimension estimate and special two-dimensional small caps reduce the missing small Farey range to arithmetic and one geometric exceptional slice; no universal small-cap sufficiency is yet asserted by this module.")),
            Describe.Lean(DescribeId.Create("divided-panel-vertex-denominator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.divided_panel_vertex_denominator"),
                H("Divided active-panel Cramer denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scale the actual real equations by a common multiple of signed row contents before applying integral Cramer to the divided nonsingular matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-content-lcm"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm"),
                H("A common integral row-content multiplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The least common multiple of the absolute row contents is positive, is divisible by each signed content in the integers, and divides their absolute product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-content-lcm-shared-divisor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm_shared_divisor"),
                H("Shared content divisor improves the multiplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If distinct contents share a factor at least two, the common multiplier divides the absolute product with that factor removed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("triple-shared-content"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.triple_shared_content"),
                H("Three small contents share a divisor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite exact arithmetic check, after bounding each content by seven, proves a product below thirty cannot have three pairwise coprime factors at least two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-panel-lcm-half"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_panel_lcm_half"),
                H("Half determinant envelope for higher terminal dimension"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three distinct actual row indices furnish a shared content factor whenever the total product is below thirty; the multiplier is at most half that product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonprimitive-panel-vertex-envelope"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.nonprimitive_panel_vertex_envelope"),
                H("Actual divided vertex height cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full determinant factors through the divided determinant and the row contents. Combining this identity with Cramer gives bounded height, improved by a factor two in the small higher-dimensional regime."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-two-panel-vertex-envelope"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_two_panel_vertex_envelope"),
                H("Exact very small two-dimensional height choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At cap at most eight the chosen height is at most six. At most seven it is two or six; at most five it is exactly two. These heights come from the divided system, not from an assumed rational vertex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-facet-or-retained-nonprimitive"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.primitive_facet_or_retained_nonprimitive"),
                H("Retain the actual nonprimitive presentation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual minimal stripe presentation either yields a primitive relative-open facet, or all retained rows are nonzero and nonprimitive. Redundant rows are not mistaken for facets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("retained-nonprimitive-vertex-envelope"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.retained_nonprimitive_vertex_envelope"),
                H("Actual full affine simplex at improved heights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transfer compactness and strictness to the actual retained rows, choose a full affine simplex and its independent tight row panels, factor those rows, and return literal original-stripe grid rays with the proven denominator bounds."))), DescribeRole.Theorem)
        )));
}
