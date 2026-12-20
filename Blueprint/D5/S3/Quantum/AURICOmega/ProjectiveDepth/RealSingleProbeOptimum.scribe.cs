using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class RealSingleProbeOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealSingleProbeOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal depth decisions for every real single probe", H("Optimal depth decisions for every real single probe"), Blocks(
            Describe.Lean(DescribeId.Create("arbitrary-real-single-depth-optimum"),
                DeclarationHandle.Create(Owner + ".word_real_single_probe_optimum"),
                H("Exact classification and attainment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The common group has order 1, 2, 3 or 12. Orders 1 and 2 attain 1-(1-p)^2/2. Orders 3 and 12 attain 1/2+p(2-3p)/4, where p is the deep zero-residue mass. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md)."))),
                DescribeRole.Theorem))));
}
