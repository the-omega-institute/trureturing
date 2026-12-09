using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WeakGammaCycleCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.";
    private static Formula Var(string name) => F.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Var(name), Colon, Sp, type, Comma, Sp, body);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak gamma cycles characterize single-scope covers of finite connected subfamilies.",
        H("Weak gamma cycles and finite connected covers"),
        Blocks(
            Describe.Lean(DescribeId.Create("weak-gamma-intersection-graph"),
                DeclarationHandle.Create(Prefix + "intersectionGraph"), H("The intersection graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite family S of subsets of an arbitrary type V, the graph has "
                    + "the scopes A in S as vertices. Two vertices A and B are adjacent exactly when A and B "
                    + "are distinct and their intersection is nonempty. The graph uses the actual intersections "
                    + "of the scopes; it has no chosen or additional edges."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weak-gamma-cycle"),
                DeclarationHandle.Create(Prefix + "WeakGammaCycle"), H("The weak gamma cycle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cycle in a family H consists of a natural length k at least three, "
                    + "scopes Y(0),...,Y(k-1) in H, and attributes a(0),...,a(k-1) in V. The scopes are "
                    + "pairwise distinct, and separately the attributes are pairwise distinct. For every i<k, "
                    + "a(i) belongs to both Y(i) and Y((i+1) mod k). The attribute a(0) is absent from every "
                    + "Y(j) with j<k other than Y(0) and Y(1). The attribute a(1) is absent from every Y(j) "
                    + "with j<k other than Y(1) and Y(2). There are no off-pair exclusions for later attributes.")),
                    Paragraph(Text("The Lean sequences are functions on the natural numbers, with every "
                    + "condition restricted to indices below k. Values at later indices carry no condition. "
                    + "A finite indexed cyclic sequence extends to this representation by repeating modulo k; "
                    + "restriction to the first k entries recovers the ordinary cyclic sequence."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finite-connected-cover-property"),
                DeclarationHandle.Create(Prefix + "FiniteConnectedCoverProperty"),
                H("One member covers the external intersection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every nonempty finite family S contained in H whose intersection "
                    + "graph is connected, and for every C in H, there is a B in S such that the intersection "
                    + "of C with the union of S is a subset of B. The scope C may itself belong to S. The "
                    + "carrier V, the whole family H, and every individual scope may be empty or infinite. "
                    + "Only S is required to be finite and nonempty."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("no-weak-gamma-cycle-iff-finite-connected-cover"),
                DeclarationHandle.Create(Prefix + "no_weakGammaCycle_iff_finiteConnectedCover"),
                H("The exact equivalence"),
                StatementSource.FromAuthor(Disp(All("V", Var("Type"),
                    All("H", Call("Set", Call("Set", Var("V"))),
                        Seq(Neg, Grp(Call("WeakGammaCycle", Var("H"))), Sp, Leftrightarrow, Sp,
                            Call("FiniteConnectedCoverProperty", Var("H"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every type V and every set H of subsets of V, there is no finite "
                        + "weak gamma cycle in H if and only if H has the finite connected cover property. "
                        + "No assertion about all infinite connected subfamilies is included.")),
                    Paragraph(Text("A cycle violates the cover property: remove Y(1), take C=Y(1), and order "
                        + "the remaining scopes as Y(2),...,Y(k-1),Y(0). The remaining family is connected. "
                        + "Both a(0) and a(1) belong to its union intersected with C, and the two exclusions "
                        + "ensure that no remaining scope contains both.")),
                    Paragraph(Text("Conversely, suppose S and C violate the cover property. Choose X in S "
                        + "with inclusion-maximal intersection with C intersected with the union of S. Choose "
                        + "an attribute alpha in that intersection but outside X, and a shortest path from X "
                        + "to any scope containing alpha. Maximality supplies an attribute beta in X and C "
                        + "absent from the endpoint. Cut the path at its last scope containing beta. The "
                        + "endpoint, C, and the cut path form a cycle. Shortness prevents repeated edge "
                        + "attributes, and the first and last occurrence conditions give exactly the two exclusions.")),
                    Paragraph(Text("The geometric argument follows Albert Atserias and Phokion G. Kolaitis, "
                        + "Gamma Acyclicity, Annotated Relations, and Consistency Witness Functions, ICDT 2026, "
                        + "Section 6 and Theorem 15, DOI 10.4230/LIPIcs.ICDT.2026.16. That paper is licensed "
                        + "CC BY 4.0. Its setting has a finite nonempty carrier and nonempty scopes. Here "
                        + "inclusion-maximality among finitely many intersections replaces cardinality maximization "
                        + "and the proof allows arbitrary carriers, families, and scopes."))), DescribeRole.Theorem))));
}
