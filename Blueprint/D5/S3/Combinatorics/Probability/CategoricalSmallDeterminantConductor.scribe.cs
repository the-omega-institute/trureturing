using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalSmallDeterminantConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalSmallDeterminantConductor", H("Complete all-determinant positive stripe conductor"), Blocks(
            Paragraph(Text("The determinant-one through determinant-five cases complete the exact stripe-grid conductor in every dimension. Primitive facet descent retains weak zero rows and preserves the full intrinsic row lattice and determinant bound. In the terminal nonprimitive case the remaining dimension is at most two. In dimension one, denominators at most two give an integer between distinct rational endpoints; denominators at most three give an exact grid point at every scale at least two, including negative endpoints. For determinant four or five the one-dimensional normalized-ray heights satisfy the exact coin and residue-height comparison. In dimension two, a pair of genuinely independent active retained nonprimitive rows has content two per row and divided determinant of magnitude one, so every extreme vertex is half-integral. A real affinely independent simplex lifts at height two and passes every required conductor scale. The completed small cases and the prior large-determinant repeated descent now prove the universal stripe conductor max(1,(D−1)(D−2)). The actual categorical table theorem consumes the literal signed target, actual marginal kernel, and a strict stripe contained in the box. The original positive box-to-stripe and own-lattice matrix kernel construction and connected sharpness assembly remain separate.")),
            Describe.Lean(DescribeId.Create("small-interval-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.small_interval_grid"),
                H("Exact terminal interval grid for determinant at most three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct rational endpoints of denominator at most two contain an integer; with denominator at most three every scale of at least two has a grid point. The proof handles translated negative intervals and all exact endpoint equality cases."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-dim-small-three-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.one_dim_small_three_grid"),
                H("Actual dimension-one stripe conductor through determinant three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual affinely independent extreme vertices and their full integer active panels supply the distinct rational interval endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-dim-small-four-five-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.one_dim_small_four_five_grid"),
                H("Actual dimension-one terminal grids for determinant four or five"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized ray height arithmetic treats the gcd-one, equal-height, and remaining mixed-height cases with exact integral coin completion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-dim-nonprimitive-vertex-half-integral"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.two_dim_nonprimitive_vertex_half_integral"),
                H("Small determinant nonprimitive extreme vertices are half-integral"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual full independent active integer panel has row contents at least two, full determinant at most five, and hence both contents equal two and the divided determinant unit magnitude. Cramer gives an exact integral numerator at height two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-dim-small-nonprimitive-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.two_dim_small_nonprimitive_grid"),
                H("Actual two-dimensional nonprimitive terminal conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A simplex of half-integral extreme vertices yields height-two integral rays; the prior genuine simplex residue height theorem gives every required conductor scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-determinant-all-dimension-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.small_determinant_all_dimension_stripe"),
                H("All-dimension small determinant stripe conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Genuine primitive facet selection recurses with preserved lattice and determinant certificates. The nonprimitive terminal dimension is at most two, and every exact small determinant case is covered."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-intrinsic-determinant-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.all_intrinsic_determinant_stripe"),
                H("Universal all-determinant positive stripe grid conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive intrinsic determinant upper bound and every dimension, a closed stripe carrier with strict nonzero-row feasibility and full intrinsic row generation has an exact integer grid at every scale at or above max(1,(D−1)(D−2))."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-capped-marginal-all-intrinsic-determinants"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor.actual_capped_marginal_all_intrinsic_determinants"),
                H("Actual all-determinant capped categorical marginal conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The universal stripe grid feeds the literal signed categorical target and verified marginal kernel. The resulting integral table is within its scaled box and has all scaled dependent categorical owner marginals."))), DescribeRole.Theorem)
        )));
}
