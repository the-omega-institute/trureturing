using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleSeamGluingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleSeamGluing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact category of successive capped-cycle gluings along conical seams",
        H("Capped-cycle gluing along conical seams"),
        Blocks(
            DescribeDeclaration("successive-compatible-capped-cycle-gluings", "Gluing",
                "Gluings start from a singleton and count the attachments",
                "At each step, embed a capped cycle of length at least six and divisible by three. "
                + "The support contains all vertices shared with the old complex and a centre "
                + "belonging to every cap whose tip edge lies in the support. The old complex "
                + "contains all supported faces of the enlarged core, including those from these "
                + "caps. The index counts an arbitrary finite succession of such steps.", DescribeRole.Definition),
            DescribeDeclaration("capped-cycle-seam-relative-collapse", "exists_attachment_collapse",
                "A compatible attachment collapses onto the old complex",
                "Apply the capped conical collapse to the enlarged core. The remaining tip edges "
                + "are private marks, and their cofaces lie in their own caps. The seam supplies "
                + "the old augmented traces at the chosen centre.", DescribeRole.Theorem),
            DescribeDeclaration("successive-capped-cycle-gluing-collapse", "exists_gluing_collapse",
                "A successive gluing collapses to its initial singleton",
                "Apply the relative collapse at the last attachment and append the collapse of "
                + "the earlier complex. The zero-step sequence is reflexive.", DescribeRole.Theorem),
            DescribeDeclaration("successive-capped-cycle-gluing-two-cover", "two_cover_of_gluing",
                "Two categorical sets cover the second ordinary subdivision",
                "The chosen centre connects each incoming block to the old face poset. Extend the "
                + "categorical partition along each seam, retaining a lower colour class containing "
                + "all singletons, and apply the double-subdivision cover theorem.", DescribeRole.Theorem),
            DescribeDeclaration("successive-capped-cycle-gluing-contractible", "contractible_face_order_complex",
                "The realized face order complex is contractible",
                "The collapse to a singleton gives contractibility of the original realization. "
                + "The barycentric realization homeomorphism transfers it to the face order complex.",
                DescribeRole.Theorem),
            DescribeDeclaration("successive-conical-seams-exact-category", "weak_category_one_and_stable_category_two",
                "Positive successions have weak category one and stable category two",
                "For every positive finite succession satisfying the seam conditions, the realized "
                + "face order complex is contractible. Every face has at most five vertices and an "
                + "embedded capped cycle enforces the two-set lower bound at every ordinary "
                + "subdivision depth. The second subdivision attains this bound.", DescribeRole.Theorem))));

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
