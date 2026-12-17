using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class ResidualStepDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The scalar spectral induction step on the full closed signed Cauchy parameter interval.",
        H("The next scalar Cauchy eigenline"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-compound-perron-full-label"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_perron_fullLabel"),
                H("The full-label block gives the compound radius and right Perron support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The compact scalar residual attains its positive radius. Its eigenvector "
                    + "maps into the block using every chosen line and one residual slot, giving "
                    + "a lower bound on the compound radius. The proper blocks lie strictly "
                    + "below this bound, so every right Perron eigenvector is fixed by the "
                    + "full-label projection. A nonzero right Perron eigenvector gives the reverse "
                    + "bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scalar-extend-biorthogonal"),
                DeclarationHandle.Create(Prefix + "continuedCauchyScalarOp_extendBiorthogonal"),
                H("The next positive scalar eigenvalue and strict residual gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The full-label equivalence sends the compound Perron line back to a "
                    + "scalar eigenline at the positive residual radius. Restricting the "
                    + "normalized left Perron functional to that block and transporting it "
                    + "through the equivalence gives a left eigenfunctional on the scalar residual. "
                    + "Composing with the scalar residual projection gives the new left "
                    + "eigenfunctional of the extended biorthogonal family. Peripheral uniqueness "
                    + "and the ordinary eigenline transfer from the compound, giving a strict gap "
                    + "on the invariant kernel of the transported functional. The conjugacy with "
                    + "the new residual restriction transfers that gap to the extended family."))),
                DescribeRole.Theorem))));
}
