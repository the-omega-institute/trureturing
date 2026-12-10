using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class EnergyTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/EnergyTransfer",
            "Positive-energy estimates for shifted and interlacing spectra.",
            "evidence-not-specified-by-formal-manifest"),
        H("Energy comparison from ordered interlacing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("adjacency-tail-energy"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/EnergyTransfer.adjacency_tail_energy"),
                H("Energy comparison from ordered interlacing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum squared positive parts over the ordered tail and use monotonicity and the endpoint difference to control the transfer from the centered adjacency spectrum."))),
                DescribeRole.Theorem))));
}
