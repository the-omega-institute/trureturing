using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleSharedMarksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleSharedMarks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical partitions across shared caps of capped cycles",
        H("Shared caps of capped cycles"),
        Blocks(
            DescribeDeclaration("shared-caps-enlarge-the-core", "sharedCore",
                "The enlarged core includes every cap with a supported tip edge",
                "Take the union of the cycle core and the full simplex of each cap whose tip edge "
                + "lies in the support.", DescribeRole.Definition),
            DescribeDeclaration("enlarged-core-seam", "Seam",
                "The seam lies in the old complex",
                "Every nonempty face of the enlarged core supported on the overlap maps into "
                + "the old complex under the block embedding.", DescribeRole.Definition),
            DescribeDeclaration("capped-cycle-shared-caps-extend-both-colours", "extend_over_capped_cycle",
                "Compatible shared caps allow both colours to extend",
                "Embed a capped cycle of length at least six and divisible by three in an ambient "
                + "complex whose nonempty faces are connected by comparisons. Require that the shared "
                + "vertices come from the support, that the old complex contains the seam, and that a "
                + "centre in the support belongs to every cap with a supported tip edge. The enlarged "
                + "core is a cone at this centre, every augmented trace belongs to the seam, and the "
                + "remaining marks are private. Starting with a categorical lower blue class of old "
                + "faces containing all old singletons and a categorical old red complement, the trace "
                + "extension gives a lower blue class in the union and two categorical classes with "
                + "exact old restrictions. Every singleton in the union is blue.", DescribeRole.Theorem),
            DescribeDeclaration("full-tetrahedral-gates-extend-both-colours", "extend_over_tetrahedral_gate",
                "Every full tetrahedral gate allows both colours to extend",
                "Take a tetrahedral face whose image lies in the old complex, with all off-gate "
                + "vertices fresh. A centre in the gate lies in every included cap because a tip edge "
                + "confines its cofaces to its cap. The old tetrahedron contains the seam. Under the "
                + "same cycle, ambient connectivity and old partition assumptions, this centre gives "
                + "the lower blue class and both categorical classes in the union, with exact old "
                + "restrictions and every singleton blue.", DescribeRole.Theorem))));

    private static DocumentBlock DescribeDeclaration(
        string id, string declaration, string title, string explanation, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(Paragraph(Text(explanation))),
            role);
}
