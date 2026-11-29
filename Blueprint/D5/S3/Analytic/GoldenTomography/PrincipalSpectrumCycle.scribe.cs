using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class PrincipalSpectrumCycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four labeled three-port spectra can agree for singular and invertible residues.",
        H("Three-port spectra of a signed four-cycle"),
        Blocks(Describe.Lean(
            DescribeId.Create("proper-port-spectra-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/PrincipalSpectrumCycle."
                + "proper_port_spectra_obstruction"),
            H("A closing-edge sign is hidden from every three-port spectrum"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Deleting any vertex leaves a two-edge path. The path determinant depends on the "
                + "squares of its two edge weights. The full residues have determinants zero "
                + "and one over sixteen thousand three hundred eighty-four."))),
            DescribeRole.Theorem))));
}
