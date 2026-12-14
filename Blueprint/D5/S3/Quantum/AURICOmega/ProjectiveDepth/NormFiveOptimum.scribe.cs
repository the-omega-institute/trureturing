using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class NormFiveOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NormFiveOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact depth decisions at primitive height five", H("Exact depth decisions at primitive height five"), Blocks(
            Describe.Lean(DescribeId.Create("norm-five-depth-optimum"),
                DeclarationHandle.Create(Owner + ".norm_five_word_optimum"),
                H("One height-five probe attains the complete-endpoint value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The primitive probe (2,1,0,0) has common group of order two. Its single reading attains the upper bound for every compared depth."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-norm-five-depth-optimum"),
                DeclarationHandle.Create(Owner + ".fourfold_norm_five_word_optimum"),
                H("The fourfold representative has the same optimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The integer-divisibility preparation uses 4(2,1,0,0). At depth two its optimal success is 7/8. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md)."))),
                DescribeRole.Theorem))));
}
