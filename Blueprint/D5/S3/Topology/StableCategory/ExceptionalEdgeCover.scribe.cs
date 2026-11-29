using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class ExceptionalEdgeCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical covers from exceptional edges",
        H("Categorical covers from exceptional edges"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-mark-categorical-cover"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_marks"),
                H("A unique marked predecessor gives a two-cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("The points above marks split into incomparable groups indexed by their unique marked predecessor. Each group moves down to its mark. Ambient paths merge the constants by moving one group at a time. If the remaining region is categorical, two ordinary subdivisions turn the two point regions into categorical lower sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exceptional-edges-cone-attachments"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_tree"),
                H("Cone attachments with exceptional edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Delete all faces containing a marked edge. If the cone apex avoids the local marks, the remaining part of each piece is still a cone. An attaching simplex with at least three vertices and at most one marked edge has a conical surviving trace. The relative fences peel the pieces along those traces. The unique-mark criterion then gives a categorical lower two-cover after two ordinary subdivisions."))),
                DescribeRole.Theorem))));
}
