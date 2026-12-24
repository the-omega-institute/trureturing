using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class WalshPriorCrossingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact finite prior areas and Walsh second moments",
        H("Exact finite prior areas and Walsh second moments"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-finite-prior-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.average_finite_area"),
                H("The finite-knot prior areas are exact"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The partition runs from zero to one in nondecreasing order. Every reliability lies in that interval, and each partition segment stays on one side of each reliability breakpoint. The weighted area then equals the sum of the displayed quadratic terms for arbitrary real weights. A probability-weighted average uses nonnegative weights with total one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-parity-second-moments"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.no_second_gain_from_parity"),
                H("Parity balance equates the selected and independent second moments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each parity sign has square one. If the total weight is one and the weighted signs sum to zero, the selected and independent second moments agree, and the independent moment minus the erased moment equals b²."))), DescribeRole.Theorem))));
}
