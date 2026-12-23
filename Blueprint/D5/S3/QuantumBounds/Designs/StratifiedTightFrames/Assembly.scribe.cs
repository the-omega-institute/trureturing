using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesAssemblyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact invariant frame families give eventual SUNTF existence.",
        H("Stratified Tight Frames Assembly"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-eventual-suntf-of-compact-invariant"),
                DeclarationHandle.Create(Prefix + "eventual_suntf_of_compact_invariant"),
                H("eventual_suntf_of_compact_invariant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 < D and 1 < N, a compact, path-connected family K of UNTFs invariant under all column permutations has a positive threshold. At every layer count R at or above it, there is a SUNTF with all R layers in K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-compact-invariant-real"),
                DeclarationHandle.Create(Prefix + "compact_invariant_real"),
                H("compact_invariant_real"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 1 < D < N, a real vector UNTF of N − D vectors in dimension D and a basis yield a compact, path-connected family of real N-column UNTF matrices invariant under column permutations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-eventual-suntf-real-of-smaller-untf"),
                DeclarationHandle.Create(Prefix + "eventual_suntf_real_of_smaller_untf"),
                H("eventual_suntf_real_of_smaller_untf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 1 < D < N, a real vector UNTF of N − D vectors in dimension D gives a positive threshold for real SUNTFs with N labels at every layer count at or above it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-eventual-suntf-real-complex-of-smaller-untf"),
                DeclarationHandle.Create(Prefix + "eventual_suntf_real_complex_of_smaller_untf"),
                H("eventual_suntf_real_complex_of_smaller_untf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 1 < D and 2D ≤ N, an existing real D-by-(N − D) UNTF matrix gives one positive threshold for both real and complex D-by-N SUNTF stacks."))),
                DescribeRole.Theorem))));
}
