using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaSplitSpectrumDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaSplitSpectrum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A characteristic root yields a direct sum or the regular Jordan class.",
        H("Centralizers when the characteristic polynomial has a root"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-split-spectrum-base-case"),
                DeclarationHandle.Create(Gid + ".split_spectrum_base_case"),
                H("Centralizer divisibility or a Jordan class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For an invertible matrix whose characteristic polynomial has a field root, its projective centralizer order is divisible by 3 or its projective class is conjugate to the regular unipotent Jordan class. A proper nonzero primary component gives the complementary line and plane. In a single primary component, the square-zero case still yields a direct sum and the regular nilpotent basis gives the matrix of the same regular unipotent element used in the Jordan centralizer calculation."))),
                DescribeRole.Theorem))));
}
