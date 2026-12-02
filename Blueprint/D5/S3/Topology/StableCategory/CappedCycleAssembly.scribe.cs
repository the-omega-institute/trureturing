using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleAssemblyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleAssembly";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Assembly of categorical supports",
        H("Assembly of categorical supports"),
        Blocks(
            Theorem("cone-deletes-to-face", "deletions_to_face",
                "A conical support folds to any contained face",
                "Delete vertices to the simplex formed by the target face and the apex. If the apex is outside the target, remove it in the last fold."),
            Theorem("trimmed-capped-cycle-folds-to-ridge", "fold_trim_to_face",
                "The remaining capped-cycle support folds to a prescribed face",
                "Only the middle cap of a protected triple can retain both tips. One of its retained centres gives a conical support."),
            Theorem("relative-missing-pivot-fence", "relative_fence_of_missing_pivot",
                "A missing pivot gives a fence relative to the retained face",
                "Combine the gap folds preserving both tips with the final collapse to a contained face."),
            Theorem("local-deletions-preserve-old-support", "deletions_of_union",
                "Local supported deletions extend across a gluing",
                "A deleted vertex is outside the common support, so each supported incident face belongs to the attached complex."),
            Theorem("successive-attachments-compose-deletions", "deletions_through_attachment",
                "Pruning preserves the old sequence of deletions",
                "After the pruning, every remaining face in the attachment lies in the shared face. This lets the earlier folds continue in the larger complex."),
            Theorem("attached-support-is-categorical", "categorical_of_attached_supports",
                "Folding attached supports gives a categorical induced support",
                "Iterate the relative local folds and contract to the original singleton."),
            Theorem("isolated-mark-has-singleton-nerve-face", "singleton_of_isolatedMark",
                "An isolated mark occurs only in its singleton nerve face",
                "Every nerve face is carried by a maximal ambient cofacet, which cannot carry another mark if it carries an isolated one."),
            Theorem("simultaneous-cofacet-mark-deletion", "exists_simultaneous_mark_deletion",
                "Unique cofacets allow simultaneous mark deletion",
                "Replace an unhit nonisolated mark by a hit mark in its unique cofacet. A nerve face and its image share a cofacet, and their union gives a fence between them."),
            Theorem("unique-cofacet-red-contraction", "categorical_aboveMarks_of_unique_cofacets",
                "Categorical supports contract regions with unhit marks of unique cofacet",
                "Use the common support on components of surviving hit marks and a singleton support for each isolated unhit mark."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);
}
