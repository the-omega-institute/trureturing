using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Hc;

internal sealed class SegmentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rows of segments joined by exclusive-or gadgets", H("Rows of segments joined by exclusive-or gadgets"),
        Blocks(
            Paragraph(Text("A row of segments is closed to a cycle. Every segment offers some options, and each option is a path from the head of the segment to the head of the next one. An exclusive-or gadget has three vertices, two tips and a middle one, with edges both ways between each tip and the middle. It joins two options: one runs through it in one direction, the other in the opposite one. The cycles through all vertices correspond to the selections of one option in every segment that use every gadget exactly once.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Segments.hcSum_weight"),
                H("hcSum_weight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The sum over the cycles through all vertices of the products of the edge weights is the sum over the selections that use every gadget exactly once of the products of the weights of the selected options, provided that no two options of one segment avoid all gadgets.")))))));
}
