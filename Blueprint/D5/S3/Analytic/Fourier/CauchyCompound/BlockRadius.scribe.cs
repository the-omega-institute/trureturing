using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class BlockRadiusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Power estimates and spectral comparison for the signed continued Cauchy compound.",
        H("Spectral radii of the continued Cauchy compound blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-compound-block-radius"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_blockRadius"),
                H("Assignment power estimates bound the chamber block radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On an assignment, each selected eigenline contributes its eigenvalue raised "
                    + "to the power of the iterate. Each residual slot contributes the norm of the "
                    + "same power of the scalar residual restriction, with fixed projection and "
                    + "inclusion norms. The coordinate actions compose on pure products and then "
                    + "on the whole product space by density. Assignments with repeated line labels "
                    + "vanish in the signed sector. Summing the remaining terms and applying "
                    + "Gelfand's formula bounds the block radius above by the product of the selected moduli times the "
                    + "residual radius raised to the number of residual slots."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scalar-residual-radius-positive"),
                DeclarationHandle.Create(Prefix + "continuedCauchyScalarOp_residualRadius_pos"),
                H("The scalar residual has positive spectral radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At degree one beyond the number of selected eigenlines, each surviving "
                    + "block has a residual slot. A zero residual radius would force a zero "
                    + "radius on every such block. The finite block decomposition would then "
                    + "annihilate the compound eigenvector that attains its positive radius."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scalar-residual-compact"),
                DeclarationHandle.Create(Prefix + "continuedCauchyScalarOp_residual_isCompact"),
                H("The scalar residual restriction is compact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The kernel of the continued scalar operator belongs to complex product L², "
                    + "so its integral operator is Hilbert–Schmidt. Compactness restricts to "
                    + "the closed invariant range of the complementary projection."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-compound-full-label-radius"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_fullLabelRadius"),
                H("The full-label block has the exact scaled residual radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At degree one beyond the number of selected lines, the full-label conjugacy "
                    + "identifies the chamber restriction with the scalar residual multiplied by "
                    + "the product of the eigenvalues. Conjugacy preserves the spectrum, and "
                    + "Gelfand's formula gives the scaling by the product of the eigenvalue moduli."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-compound-proper-block-radius"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_properBlockRadius_lt"),
                H("Proper-subset blocks lie strictly below the full-label block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume that the scalar residual radius is strictly smaller than each selected "
                    + "eigenvalue modulus. At degree one beyond the number of selected lines, a "
                    + "proper-subset block contributes one extra residual factor for each omitted "
                    + "line. The positive residual radius is strictly smaller than every replaced "
                    + "modulus, which gives the strict comparison."))),
                DescribeRole.Theorem))));
}
