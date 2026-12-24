using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class MomentSumsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/MomentSums",
            "Grouping cubic and quartic trace expectations by edge multiplicity.",
            "evidence-not-specified-by-formal-manifest"),
        H("Quartic sum by multiplicity pattern"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sum-word-weight-trace-four"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/MomentSums.sum_wordWeight_trace_four"),
                H("Quartic sum by multiplicity pattern"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weighted quartic trace sum splits into the one-edge fourth moments and the traces for distinct paired edges. The weight for a paired word is one at interior p because both standardized second moments are one."))),
                DescribeRole.Theorem))));
}
