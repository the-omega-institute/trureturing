using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class SharpPrimitiveHeightDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/SharpPrimitiveHeight";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least primitive squared height is five", H("The least primitive squared height is five"), Blocks(
            Describe.Lean(DescribeId.Create("primitive-height-five-sharp"),
                DeclarationHandle.Create(Owner + ".sharp_primitive_height"),
                H("Height five is necessary and sufficient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("At every comparison depth at least two, primitive squared heights at most four have the strictly smaller compressed optimum. The primitive probe (2,1,0,0) attains the full endpoint optimum. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md)."))),
                DescribeRole.Theorem))));
}
