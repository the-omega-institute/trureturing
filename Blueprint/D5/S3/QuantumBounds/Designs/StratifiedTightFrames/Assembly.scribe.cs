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
                Blocks(Paragraph(Text("An invariant compact path-connected family of UNTFs supplies all layers above a threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-compact-invariant-real"),
                DeclarationHandle.Create(Prefix + "compact_invariant_real"),
                H("compact_invariant_real"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A smaller real vector UNTF and a basis provide the compact invariant family in the matrix carrier."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-eventual-suntf-real-of-smaller-untf"),
                DeclarationHandle.Create(Prefix + "eventual_suntf_real_of_smaller_untf"),
                H("eventual_suntf_real_of_smaller_untf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real UNTF of size N − D gives eventual real stratification at size N."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesassembly-eventual-suntf-real-complex-of-smaller-untf"),
                DeclarationHandle.Create(Prefix + "eventual_suntf_real_complex_of_smaller_untf"),
                H("eventual_suntf_real_complex_of_smaller_untf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One smaller real UNTF gives a common real and complex threshold in the half range."))),
                DescribeRole.Theorem))));
}
