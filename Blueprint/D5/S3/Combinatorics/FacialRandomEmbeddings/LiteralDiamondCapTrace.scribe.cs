using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class LiteralDiamondCapTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact four-state cap transfer",
        H("Exact four-state cap transfer"), Blocks(
            Describe.Lean(DescribeId.Create("literal-diamond-weighted-cap-trace"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_weighted_cap_trace"),
                H("All positive weighted closed trace powers survive cap compression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The receiving cap retains its original left length and entire destination weight. Only the previous cap's outgoing length is needed. This quotient composes with the cap branch of the literal diamond sampler without treating physical gluing or a complete joint law as already formalized."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-diamond-cap-threshold-trace"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_threshold_trace"),
                H("The twelve-cutoff cap transfer has a literal four-by-four integer matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact matrix comes from the actual 64 normalized directed local codes. Through columns are zero here. The global identification of the physical event with this cap branch is not asserted by this Lean declaration."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-diamond-cap-four-lag"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.four_lag"),
                H("The complete cap-threshold trace sequence obeys a four-term recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recurrence follows by multiplying the exact matrix polynomial identity by arbitrary powers and taking traces. It is not extrapolated from finite samples."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-diamond-cap-no-three-lag"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.no_three_lag"),
                H("Four initial tail equations exclude every rational three-lag relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An exact linear combination of four equations contradicts a nonzero integer certificate. The conclusion is limited to homogeneous linear recurrences; it does not exclude nonlinear or time-varying compression."))),
                DescribeRole.Theorem))));
}
