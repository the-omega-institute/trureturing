using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleSupport";
    private const string Library = "D5/L/Topology/trureturing2026trianglefreedualblocks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Folding supports in capped cycles",
        H("Folding supports in capped cycles"),
        Blocks(
            Theorem("centre-avoids-active-caps", "insert_centre_mem_of_missing_tips",
                "A retained centre dominates a link when all incident caps omitting it lose a tip",
                "Each such cap restricts to a face of the core. All other incident caps already contain the centre."),
            Theorem("cap-tip-removal-exposes-centre", "insert_capCentre_mem_of_missing_tip",
                "A cap missing a tip exposes its omitted centre as a dominator",
                "The three caps incident to a link vertex omit distinct centres. Losing a tip of one of them therefore lets all faces through that link be enlarged by its omitted centre, if retained."),
            Theorem("link-gap-exposes-residue-centre", "insert_residueCentre_mem",
                "A link next to a gap can fold to its own retained residue centre",
                "The missing neighbour is a missing tip of the cap pivoted at the link vertex."),
            Theorem("proper-link-support-folds-to-path", "folds_to_protectedSupport",
                "A proper link support folds while preserving a consecutive protected path",
                "The complement of the protected path has a selected and a missing vertex whenever a deletion is needed. A transition gives the next fold. Finite induction preserves all centres and the protected path."),
            Theorem("proper-link-support-is-categorical", "categorical_of_proper_support",
                "Proper capped-cycle supports with the centres are categorical",
                "The vertex folds induce a fence of order maps on nonempty faces. At the surviving path of at most three links, at most one cap retains both tips. A centre of that cap cones off the terminal support."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Library)),
            Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);
}
