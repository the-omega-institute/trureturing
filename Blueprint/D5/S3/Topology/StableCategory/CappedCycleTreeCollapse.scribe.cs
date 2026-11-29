using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleTreeCollapseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleTreeCollapse";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tetrahedral gluings of capped cycles collapse to the initial tetrahedron. "
        + "With an embedded block, the face poset has weak category one and stable category two. "
        + "This family advances Question 6.3 independently of the general finite-space claim, which remains open.",
        H("Relative collapses of capped-cycle gluings"),
        Blocks(
            Theorem("capped-cycle-attachment-collapse", "exists_capped_cycle_attachment_collapse",
                "An attachment collapses relative to the old complex",
                "For a cycle length at least six and divisible by three, embed the capped cycle "
                + "with its tetrahedral gate in the old complex and fresh vertices off the gate. "
                + "First toggle a pivot on each nonentering cap while preserving its tip edge. "
                + "Then toggle the common centre in the gate on the remaining exterior faces."),
            Theorem("capped-cycle-gluing-collapse", "exists_capped_cycle_gluing_collapse",
                "A capped-cycle gluing collapses onto its initial tetrahedron",
                "Append the relative attachment sequences in reverse gluing order. The sequence "
                + "ends at the simplex on the four initial vertices."),
            Theorem("capped-cycle-gluing-contractible-realization", "contractible_realization_of_capped_cycle_gluing",
                "The realization of a capped-cycle gluing is contractible",
                "The collapse gives a homotopy equivalence with the nonempty convex realization "
                + "of the initial simplex."),
            Theorem("capped-cycle-gluing-contractible-order-complex", "contractible_face_order_complex_of_capped_cycle_gluing",
                "The face order complex is contractible",
                "Its realization is that of the barycentric subdivision. The barycentric realization "
                + "homeomorphism transfers contractibility, giving weak category one for the face poset."),
            Theorem("capped-cycle-gluing-weak-one-stable-two",
                "contractible_order_complex_and_stable_category_two_of_capped_cycle_gluing",
                "With an embedded capped-cycle block, weak category is one and stable category is two",
                "If the gluing contains an embedded capped cycle of length at least six and divisible "
                + "by three, the joint conclusion gives contractibility of the realized face order "
                + "complex and least cover size two among all ordinary subdivision depths."))));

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
