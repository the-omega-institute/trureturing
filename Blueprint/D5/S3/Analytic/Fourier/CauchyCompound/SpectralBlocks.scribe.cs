using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class SpectralBlocksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite invariant blocks of the signed continued Cauchy compound.",
        H("Finite invariant blocks of the signed continued Cauchy compound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-assignment-projection-mul"),
                DeclarationHandle.Create(Prefix + "assignmentProjection_mul"),
                H("Assignment projections are pairwise annihilating"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each label assignment applies one scalar projection in every coordinate. "
                    + "If two assignments differ in any slot, their composition has a zero factor there. "
                    + "If they agree in every slot, scalar idempotence recovers the original assignment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-assignment-projection-sum"),
                DeclarationHandle.Create(Prefix + "sum_assignmentProjection"),
                H("The assignments resolve the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Expanding the product of the scalar resolutions of the identity gives the sum over "
                    + "all label assignments on pure products. Density extends the sum to all of product L²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-assignment-repeat-vanishes"),
                DeclarationHandle.Create(Prefix + "assignmentProjection_eq_zero_of_repeat"),
                H("Repeated simple labels vanish on signed vectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When two slots carry the same simple line, their projected factors are scalar multiples "
                    + "of the same vector. Swapping those slots fixes the assignment image. The swap also "
                    + "commutes with that assignment and negates every signed vector, forcing its image to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-grouped-projection-antisymmetry"),
                DeclarationHandle.Create(Prefix + "blockProjection_mem"),
                H("Grouping by labels and residual count preserves antisymmetry"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Coordinate permutations preserve the set of simple labels and the number of residual slots. "
                    + "They reindex the sum over the assignments in a group, so the grouped projection commutes "
                    + "with every permutation and preserves the signed sector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-grouped-projection-size"),
                DeclarationHandle.Create(Prefix + "blockProjection_eq_zero_of_size"),
                H("Every surviving group accounts for all slots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A surviving assignment uses each selected simple line once. The number of selected lines "
                    + "plus the residual count must therefore be the degree of the compound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-biorthogonal-split-invariant"),
                DeclarationHandle.Create(Prefix + "blockProjection_commute"),
                H("Commuting scalar projections give invariant product blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A scalar operator commuting with the scalar projections commutes with their coordinate "
                    + "products and hence with each grouped projection. Biorthogonal right eigenvectors and "
                    + "left eigenfunctionals with matching eigenvalues supply such projections. The residual "
                    + "projection is the identity minus their sum, with range the joint kernel of the functionals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-compound-chamber-blocks"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_blocks"),
                H("The continued Cauchy compound has an invariant chamber decomposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The signed chamber isometry transports the grouped projections to the actual "
                    + "ordered-chamber compound on the closed parameter interval. These bounded projections "
                    + "sum to the identity and have pairwise zero products. Their closed ranges are invariant "
                    + "because the projections commute with the continued compound operator."))),
                DescribeRole.Theorem))));
}
