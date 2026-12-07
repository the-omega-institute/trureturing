using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.DependencyTopology;

internal sealed class DominatorCutCriterionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dominance is exactly deletion disconnection unless the deleted vertex is both root and target.",
        H("Dominator Cut Criterion"),
        Blocks(
            Paragraph(Text(
                "A directed path of a relation edge on a type V is a finite chain of edge steps. "
                + "A vertex u dominates a target v from a root when every directed path from the "
                + "root to v contains u. Deleting u retains exactly the edges whose two endpoints "
                + "are both different from u. A dominator distinct from its target cuts every "
                + "rooted path to that target. This document proves the converse and the resulting "
                + "exact criterion. Dominators are a classical notion in the analysis of flow graphs; "
                + "their characterization by single-vertex deletion is folklore, and no numbered "
                + "statement of it with a page reference is known to us.")),
            Describe.Lean(
                DescribeId.Create("avoiding-path-lifts-to-deleted-relation"),
                DeclarationHandle.Create(Prefix + "toDeleteVertex"),
                H("Paths that avoid a vertex survive its deletion"),
                StatementSource.FromAuthor(LiftFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The construction recurses on the path. The empty path at an endpoint is "
                    + "kept. At a step from first to second, the vertex first differs from deleted "
                    + "because the path avoids its own start, and second differs from deleted because "
                    + "the remaining path starts at second and avoids deleted. Hence the step is an "
                    + "edge of the deleted relation, and the recursion lifts the remaining path."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("deletion-disconnection-forces-dominance"),
                DeclarationHandle.Create(Prefix + "dominates_of_unreachable_after_delete"),
                H("Deletion disconnection forces dominance"),
                StatementSource.FromAuthor(ConverseFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take any directed path from the root to v in the original relation. If "
                        + "it avoided u, the lift above would be a directed path from the root to v "
                        + "in the deleted relation, contrary to the hypothesis. So every such path "
                        + "contains u.")),
                    Paragraph(Text(
                        "No condition on u, the root or v is needed. When u, the root and v "
                        + "coincide, the empty path at the root lies in the deleted relation, so "
                        + "the hypothesis is false and the implication holds vacuously."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dominance-iff-deletion-disconnection"),
                DeclarationHandle.Create(Prefix + "dominates_iff_unreachable_after_delete"),
                H("Dominance is single-vertex deletion disconnection unless u, the root and v coincide"),
                StatementSource.FromAuthor(CriterionFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(
                        Text(
                            "The reverse implication is the previous theorem. For the forward "
                            + "implication with u different from v, a path of the deleted relation "
                            + "maps back to an original path avoiding u, which contradicts dominance; "
                            + "this is "),
                        Ref("D5/S3/ConceptDynamics/DependencyTopology/DominatorCut."
                            + "unreachable_after_delete_of_dominates"),
                        Text(". When u equals v, the hypothesis makes the root "
                        + "different from v. A path of the deleted relation that ends at the "
                        + "deleted vertex has no last step, because that step would enter the "
                        + "deleted vertex, so it is the empty path and starts there. Its start is "
                        + "the root, which is different from v, so no such path exists.")),
                    Paragraph(Text(
                        "The hypothesis cannot be removed. If u, the root and v are one vertex, "
                        + "dominance holds because every path contains its own end, while the empty "
                        + "path at the root survives the deletion; the equivalence then fails for "
                        + "every type and every relation. When u equals v and the root is different, "
                        + "both sides hold. On the chain from 0 to 3 through 1 and 2 with the extra "
                        + "edge from 1 to 3, the vertex 1 dominates 3 from 0, while deleting 2 leaves "
                        + "the path through the extra edge, so 2 does not dominate 3."))),
                DescribeRole.Theorem))));

    private static Formula Arrow(Formula source, Formula target) =>
        Seq(source, Sp, To, Sp, target);

    private static Formula Binders()
    {
        Formula vertex = F.Id("V");
        return Seq(
            Forall, Sp, vertex, Colon, Sp, Operatorname, Grp(F.Id("Type")), Comma, RowBreak, Grp(),
            F.Id("root"), Comma, Sp, F.Id("u"), Comma, Sp, F.Id("v"),
            Colon, Sp, vertex, Comma, RowBreak, Grp(),
            F.Id("edge"), Colon, Sp,
            Arrow(vertex, Arrow(vertex, Seq(Operatorname, Grp(F.Id("Prop"))))),
            Comma, RowBreak, Grp());
    }

    private static Formula DeletedPaths() => Call(
        "Nonempty",
        Call("DirectedPath", Call("deleteVertex", F.Id("edge"), F.Id("u")), F.Id("root"), F.Id("v")));

    private static Formula Dominance() =>
        Call("Dominates", F.Id("root"), F.Id("edge"), F.Id("u"), F.Id("v"));

    private static Formula LiftFormula()
    {
        Formula vertex = F.Id("V");
        Formula path = F.Id("path");
        Formula deleted = F.Id("deleted");
        Formula first = F.Id("first");
        Formula last = F.Id("last");
        Formula avoids = Seq(Neg, Sp, Call("Contains", path, deleted));

        return Disp(Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, vertex, Colon, Sp, Operatorname, Grp(F.Id("Type")), Comma, RowBreak, Grp(),
            F.Id("edge"), Colon, Sp,
            Arrow(vertex, Arrow(vertex, Seq(Operatorname, Grp(F.Id("Prop"))))),
            Comma, RowBreak, Grp(),
            deleted, Colon, Sp, vertex, Comma, RowBreak, Grp(),
            first, Comma, Sp, last, Colon, Sp, vertex, Comma, RowBreak, Grp(),
            path, Colon, Sp, Call("DirectedPath", F.Id("edge"), first, last), Comma, RowBreak, Grp(),
            Call("toDeleteVertex", path), Colon, Sp,
            Open, avoids, Close, Sp, To, Sp,
            Call("DirectedPath", Call("deleteVertex", F.Id("edge"), deleted), first, last),
            Dot,
            End, Grp(F.Id("gathered"))));
    }

    private static Formula ConverseFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Binders(),
        Neg, Sp, DeletedPaths(), Sp, Rightarrow, Sp, Dominance(), Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula CriterionFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Binders(),
        Open, F.Id("u"), Sp, Neq, Sp, F.Id("v"), Sp, Lor, Sp,
        F.Id("root"), Sp, Neq, Sp, F.Id("v"), Close, Sp, Rightarrow, RowBreak, Grp(),
        Open, Dominance(), Sp, Leftrightarrow, Sp, Neg, Sp, DeletedPaths(), Close, Dot,
        End, Grp(F.Id("gathered"))));
}
