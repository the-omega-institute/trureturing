using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.RemovableMatching;

internal sealed class UniversalVertexDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/RemovableMatching/UniversalVertex.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Removing a universal vertex lowers the size and cut budget of a removable matching by one.",
        H("Removable matchings and a universal vertex"),
        Blocks(
            Paragraph(Text("Write G = H ∨ {u} for the complete join of the interior graph H with a singleton. "
                + "A removable matching of size s at budget b consists of s disjoint edges whose deletion "
                + "leaves a connected graph after any further deletion of at most b vertices. "
                + "Both s and b may be zero.")),
            Node("remove-universal-vertex", "Remove the universal vertex", "remove_universal_vertex",
                "For any simple graph H, a removable matching of size s + 1 at budget b + 1 in G gives "
                + "one of size s at budget b in H. At most one matching edge meets u, so at least s "
                + "matching edges lie in H. Test each interior cut together with u, then restore any "
                + "surplus interior matching edges. Restoring edges preserves connectivity."),
            Node("add-universal-vertex", "Add the universal vertex", "add_universal_vertex",
                "Let H be finite and let I be a removable matching of size s at budget b in H. If I "
                + "leaves a vertex v unmatched and v has degree at least b + 2 in H, adjoining uv to I "
                + "gives a removable matching of size s + 1 at budget b + 1 in G. If the cut deletes u, "
                + "the interior cut has size at most b. If u survives, it retains its edge to every other "
                + "survivor except v. If v also survives, some neighbor in H survives because at most "
                + "b + 1 vertices were deleted. Its edge to v was untouched by I, so v reaches u."),
            Node("equivalence", "Equivalence of matching existence",
                "removable_matching_completeJoin_punit_iff",
                "Let H be finite with at least 2s + 1 vertices and minimum degree at least b + 2. "
                + "The join G has a removable matching of size s + 1 at budget b + 1 if and only if "
                + "H has one of size s at budget b. At most 2s vertices meet the interior matching, "
                + "so an unmatched vertex satisfies the degree bound for adding the spoke."),
            Paragraph(Text("For the k = 3 case of Conjecture 5.4, let G be 3-connected with order at least "
                + "eight and minimum degree at least four, and suppose G has a universal vertex u. "
                + "Deleting u gives a 2-connected H of order at least seven and minimum degree at least "
                + "three. Hwang and Kim's Theorem 1.3 applies to 2-connected graphs of order at least six "
                + "and minimum degree at least three. It gives a removable three-edge matching in H "
                + "exactly when H is not a wheel. With s = 3 and b = 1, the equivalence gives a "
                + "3-removable four-edge matching in G exactly when H is not a wheel. A wheel in H "
                + "gives a cycle joined to two adjacent hubs in G. The two nonadjacent hubs in the other "
                + "exceptional join cannot supply a universal vertex, and each cycle vertex has degree "
                + "four while the order is at least eight. "
                + "[Theorem 1.3](https://arxiv.org/html/2609.06918v2#S1.Thmtheorem3) · "
                + "[Observation 5.3](https://arxiv.org/html/2609.06918v2#S5.Thmtheorem3) · "
                + "[Conjecture 5.4](https://arxiv.org/html/2609.06918v2#S5.Thmtheorem4).")))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
