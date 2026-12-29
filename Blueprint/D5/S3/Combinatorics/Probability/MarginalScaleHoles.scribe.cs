using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class MarginalScaleHolesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "MarginalScaleHoles",
        H("Exact saturation scales of sparse categorical margins"), Blocks(
            Describe.Lean(DescribeId.Create("marginal-scale-total-table"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalScaleHoles.total_table"),
                H("Mass of the cyclic count table"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For two equal-length alternating cycles, each local matching pair has sum m. The literal hidden-cell mass is twice the cycle half-length times m, independently of the signed allocation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-scale-positive-multiple"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalScaleHoles.strictly_positive_multiple"),
                H("A strictly positive multiple of the target"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The binary third margin counts all positive matching edges of one cycle and all but one of the other. At scale twice l plus one, assigning one count to each positive matching edge makes every hidden-cell count strictly positive and realizes the target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-scale-feasible-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalScaleHoles.scaled_feasible_iff"),
                H("Exact numerical semigroup of feasible scales"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Uniform first and second margins force one constant positive matching count per cycle. The remaining binary margin is exactly the sum of l times one count and l plus one times the other. Nonnegative integral feasibility is therefore equivalent to membership in that two-generator numerical semigroup, including scale zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-scale-exact-hole"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalScaleHoles.exact_hole"),
                H("A lattice-cone hole of exact least saturation scale"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The unit target lies in the lattice of the actual incidence columns by a signed integer table. A positive multiple admits a strictly positive table, so the unit target also lies in the real nonnegative cone. No positive integer scale below l is feasible, while scale l is attained. Thus the least scaling needed for this genuine lattice-cone hole grows without bound as l grows."))), DescribeRole.Theorem),
            Paragraph(Text("The broader edge-disjoint-cycle cactus normality criterion and sharp common multiplier by the exponents of independent-column lattice quotients are written-level results, not claims of the Lean declarations. Numerical-semigroup conductor and gap count follow by elementary division; their explicit formulas are likewise not separately formalized here.")))));
}
