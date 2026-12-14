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
                H("The compound Perron data are supported on the full-label block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The compact scalar residual attains its positive radius. Its eigenvector "
                    + "maps into the block using every chosen line and one residual slot, giving "
                    + "a lower bound on the compound radius. The proper blocks lie strictly "
                    + "below this bound, so the right Perron vector lies in the full-label block "
                    + "and gives the reverse bound. The resolvent on each proper block makes "
                    + "the left Perron functional vanish on that block."))),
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
                    + "normalized left Perron functional to that block and composing with "
                    + "the scalar residual projection gives the new left eigenfunctional. "
                    + "The extended family is biorthogonal. Peripheral uniqueness and line "
                    + "simplicity transfer from the compound, so the compact splitting "
                    + "lemma bounds the radius on the new common kernel strictly below "
                    + "the adjoined eigenvalue."))),
                DescribeRole.Theorem))));
}
