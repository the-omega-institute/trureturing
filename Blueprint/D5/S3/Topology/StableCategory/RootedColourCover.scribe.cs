using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class RootedColourCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two categorical colours through simplex attachments",
        H("Two categorical colours through simplex attachments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rooted-attachments-extend-two-colours"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RootedColourCover.categorical_colours_of_rooted_attachments"),
                H("Extend the colouring of the root simplex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("The colouring extends across a relative vertex fold by assigning each new vertex the colour of its image. In a cone with one exceptional edge, an endpoint outside the attaching simplex can make the edge bichromatic. Each monochromatic region then contracts through the ambient cone into its retained trace, or contracts independently when that trace is empty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rooted-attachments-one-subdivision-two-cover"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RootedColourCover.has_categorical_cover_of_rooted_attachments"),
                H("One ordinary subdivision gives a lower two-cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Faces meeting a given colour contract by first restricting to that colour. A chain belongs to the lower region of any colour meeting its least face. Lifting the contractions to chains gives the categorical lower cover. The PL dual-block argument supplies the attachment hypotheses separately."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-cones-extend-colours"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RootedColourCover.two_cones_extend_colours"),
                H("Extend a colouring across a two-facet interface"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Two cones meet along the two facets of one ridge. Split the two extra vertices when a prescribed colour is free. If those vertices are pinned to the same colour, give a free ridge vertex that colour and use the fact that their edge is absent from the second cone. The two traces admit the relative cone fences, with independent contractions for empty traces."))),
                DescribeRole.Theorem))));
}
