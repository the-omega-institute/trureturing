using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class SameDepthNestedCarrierLiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative cone covers over subdivided bases",
        H("Relative cone covers over subdivided bases"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-two-cover-over-iterated-base-subdivision"),
            DeclarationHandle.Create($"{Module}.two_cover_of_iterated_base_subdivision"),
            H("Nested carriers give a two-cover over every ordinary subdivision of the retained base"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "Give a face label the red colour when its face meets old red. "
                + "Use the flag of old carriers over the red intersection as the new carrier. "
                + "The complementary chain keeps its bound on image-face size after subdivision. "
                + "Iterate these two constructions, then adjoin the apex to the resulting base."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-cone-two-cover-simply-connected-base"),
                DeclarationHandle.Create($"{Module}.relative_cone_cover_of_simply_connected_base"),
                H("A base subdivision of a simply connected three-complex gives a relative cone two-cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
                Blocks(Paragraph(Text(
                    "The first base subdivision has four ranks, which split into two graphs. "
                    + "Their nullhomotopies drive the common-depth tetrahedral refinement. "
                    + "The two ambient categorical colours give a lower two-cover after one ordinary subdivision of the resulting relative cone's face poset."))),
                DescribeRole.Theorem))));
}
