using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class PentagonColourCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extending a two-colouring of a pentagonal core",
        H("Extending a two-colouring of a pentagonal core"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pentagonal-core-separate-supports"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/PentagonColourCover.exists_separately_supported_colouring"),
                H("Two supporting vertices of the central facet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Choose two eligible central vertices with distinct spoke values, one of them free. Colour that value opposite to the other. Each colour then has a supporting vertex p whose spoke value has the other colour. A monochromatic face in a spoke or connector omitting p cannot contain that spoke value, so it extends by p in the central facet or the other spoke. The geometric reduction from link cycles to the described core is given separately in the Library. With one pendant link cycle, the Library proof preserves an arbitrary entering-facet colouring by choosing eligible supports on the retained paths and treating the exceptional edge at the leaf. The rooted one-subdivision cover can therefore use these blocks in any position."))),
                DescribeRole.Theorem))));
}
