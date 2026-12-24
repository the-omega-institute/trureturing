using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class IncidentCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/IncidentCount",
            "Counting ordered and unordered pairs of incident edges.",
            "evidence-not-specified-by-formal-manifest"),
        H("Enumeration of incident edge pairs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("card-unordered-incident"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/IncidentCount.card_unorderedIncident"),
                H("Enumeration of incident edge pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An unordered pair of distinct incident edges determines its common endpoint and the unordered pair of other endpoints. This counts the pairs by a vertex and two distinct neighbors in the complete graph of possible edges."))),
                DescribeRole.Theorem))));
}
