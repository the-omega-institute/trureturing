using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class RootConeColourDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical colouring of a two-cone root",
        H("Categorical colouring of a two-cone root"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-common-vertex-faces-give-categorical-colours"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RootConeColour.two_cones_categorical_colours"),
                H("Two faces cover the shared vertices of the cones"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Give private vertices their cone's colour. Assign each common vertex to one of the two chosen faces containing it. A monochromatic face in the other cone has all its vertices in the chosen face, so it lies in its assigned cone as well. This gives a root colouring that can be extended across subsequent simplex attachments. The Library checks the three-facet and four-facet dual-path applications."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("categorical-colours-glue-across-a-relative-branch"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RootConeColour.categorical_colours_union_of_relative_branch"),
                H("Attach a branch along one colour's relative contraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("The chosen colour's fence fixes every shared point and lands in the old lower set. It extends by the identity there. The other colour has disjoint lower regions and joins their ambient contractions through comparability paths. This is the gluing step for the subdivision cover with independently coloured branches."))),
                DescribeRole.Theorem))));
}
