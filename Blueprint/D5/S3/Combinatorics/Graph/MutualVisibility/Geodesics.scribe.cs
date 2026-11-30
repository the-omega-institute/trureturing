using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class GeodesicsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MutualVisibility/Geodesics.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/fresanfigueroa2026mutualvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original-host mutual visibility and the auxiliary geometry of the full mixed reconfiguration graph.",
        H("Rooted original-geodesic geometry"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shortest-member-dist"),
                DeclarationHandle.Create(Prefix + "shortest_member_dist"),
                H("Distance through a vertex of a shortest walk"),
                StatementSource.FromAuthor(Disp(ShortestMemberFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a walk from u to v attains their distance and its support contains a, the distances from u to a and from a to v sum to the distance from u to v."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("visible-comparability-triangle"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/MutualVisibility/Geodesics.visible_comparability_triangle"),
                H("A visible set has no comparability triangle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Three selected labels of one mutually visible set cannot be pairwise comparable under strict mandatory ancestry towards a common root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-neighbor-height"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/MutualVisibility/Geodesics.common_neighbor_height"),
                H("Height of an actual common neighbor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If u strictly dominates v towards w and y is adjacent to both u and v, the root distance of y equals the root distance of u plus one."))),
                DescribeRole.Theorem),

            Describe.Lean(
                DescribeId.Create("mandatory"),
                DeclarationHandle.Create(Prefix + "Mandatory"),
                H("Mandatory original geodesics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A vertex is mandatory between two endpoints when every original-host walk attaining their distance contains it. This universal relation is used only as auxiliary geometry; source visibility remains existential."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dominates"),
                DeclarationHandle.Create(Prefix + "Dominates"),
                H("Strict ancestry towards one root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The nearer vertex is distinct from the root and from the farther vertex and is mandatory on every shortest path from the farther vertex to the root. Distance additivity makes its root distance strictly smaller."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("inward-replacement"),
                DeclarationHandle.Create(Prefix + "inward_replacement"),
                H("Inward replacement of a visible common-neighbor triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let the host be connected, let u strictly dominate v towards w, let y be adjacent to both u and v, and let p be adjacent to u with root distance one less than u. If the original triple u,v,y is visible, then p differs from v and y. There are configurations Q with labels p,v,y and P with labels p,y, an actual-host-edge slide from the original triple to Q, and a token removal from Q to P. The root-distance sum of the terminal pair is strictly smaller than that of u,v. The proof first forces the height of y and the exact distances from p to y and v, then builds existential geodesic witnesses from the predecessor edge and the original visible triple.")))))));
    private static Formula ShortestMemberFormula()
    {
        var vert = F.Id("V");
        var graph = F.Id("H");
        var u = F.Id("u");
        var v = F.Id("v");
        var a = F.Id("a");
        var walk = F.Id("p");
        var distance = Add(Call("dist", graph, u, a), Call("dist", graph, a, v));
        var shortest = Equal(Call("length", walk), Call("dist", graph, u, v));
        var member = new Formula.Relation(a, FormulaRelationOperator.MemberOf, Call("support", walk));
        var body = new Formula.Logic(shortest, FormulaLogicOperator.Implies,
            new Formula.Logic(member, FormulaLogicOperator.Implies,
                Equal(distance, Call("dist", graph, u, v))));
        return Bound("V", new Formula.NamedConstant(FormulaIdentifier.Create("Type")),
            Seq(OpenBracket, Call("DecidableEq", vert), CloseBracket, Comma, Sp,
                Bound("H", Call("SimpleGraph", vert),
                    Bound("u", vert, Bound("v", vert, Bound("a", vert,
                        Bound("p", Call("Walk", graph, u, v), body)))))));
    }

    private static Formula Bound(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
