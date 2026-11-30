using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeNestedCarriersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nested carriers in a relative derived cone",
        H("Nested carriers in a relative derived cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-nested-carriers-two-cover"),
            DeclarationHandle.Create($"{Module}.two_cover_of_relative_cone_nested_carriers"),
            H("Nested carriers for one colour and a graph factor for the other give a stable two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "Enlarge each exterior carrier to the union of its nested old faces. "
                + "Move the old vertices to their carrier labels in decreasing carrier size. "
                + "The resulting exterior flag can adjoin the cone apex."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-cone-nested-carriers-projection"),
                DeclarationHandle.Create($"{Module}.two_cover_of_relative_cone_nested_carriers_of_projection"),
                H("Separate sections on the two colours transport a stable two-cover certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
                Blocks(Paragraph(Text(
                    "Pull each chain back along its own colour section and project its images. "
                    + "Direct image preserves nested carriers and cannot increase the size of a graph face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-cone-both-nested-carriers"),
                DeclarationHandle.Create($"{Module}.two_cover_of_relative_cone_both_nested_carriers"),
                H("Nested carriers for both colours give a two-cover after one subdivision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
                Blocks(Paragraph(Text(
                    "For each induced old colour, a contiguity chain moves its inclusion to a vertex map that selects from nested retained faces. "
                    + "Trim exterior supports to each old colour in increasing carrier size. "
                    + "The old vertices stay fixed during the trim. Apply the nested-carrier contraction on each projected region and take the resulting two lower sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-cone-embedded-subcone-categorical"),
                DeclarationHandle.Create($"{Module}.embedded_subcone_categorical"),
                H("Nested carriers give a categorical embedded subcone"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
                Blocks(Paragraph(Text(
                    "The source is the literal relative cone of a subcomplex. "
                    + "Interpret its exterior supports as faces of that subcomplex and lift the old contiguity chain. "
                    + "The nested carriers then let the image move to the ambient cone apex."))),
                DescribeRole.Theorem))));
}
