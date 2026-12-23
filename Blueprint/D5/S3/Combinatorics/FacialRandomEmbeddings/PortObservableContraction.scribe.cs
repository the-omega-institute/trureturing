using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class PortObservableContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact observation after hidden port contraction",
        H("Exact observation after hidden port contraction"), Blocks(
            Describe.Lean(DescribeId.Create("visible-raw-pairs"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PortObservableContraction.exact_visible"),
                H("Keep every visible raw-pair probe"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The visible restriction sees only which named hidden ports share an equivalence class. Detached hidden cycles contribute no connection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("port-wiring-signature"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PortObservableContraction.joinSig"),
                H("Compose interface readouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A raw component composition descends to the exact external port connectivity; the ambient vertex types can differ."))), DescribeRole.Theorem))));
}
