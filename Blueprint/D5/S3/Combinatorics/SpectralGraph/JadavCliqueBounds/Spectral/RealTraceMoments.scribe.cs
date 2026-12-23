using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class RealTraceMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RealTraceMoments",
            "Real matrix trace moments give the spectral input of the comparison event.",
            "evidence-not-specified-by-formal-manifest"),
        H("Real trace moments suffice for the graph comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cliquebound-probability-tendsto-one-of-real-trace-moments"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RealTraceMoments.cliquebound_probability_tendsto_one_of_real_trace_moments"),
                H("Real trace moments suffice for the graph comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The traces of the real normalized matrices agree with the spectral trace observations in the filter argument. The order-one through order-four real trace concentration hypotheses therefore imply the exact comparison event."))),
                DescribeRole.Theorem))));
}
