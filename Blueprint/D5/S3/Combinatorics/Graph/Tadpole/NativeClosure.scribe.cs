using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class NativeClosureDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var m = F.Id("m");
        var n = F.Id("n");
        var s = F.Id("S");
        var finsets = Call("Finset", Call("Vertex", m, n));
        var fullSet = Seq(Operatorname, Grp(F.Id("Finset")), Dot, Operatorname, Grp(F.Id("univ")));
        var observerConditions = Call("ObserverConditions", FinsetCall("toLeft", s), FinsetCall("toRight", s));
        var characterization = Seq(Call("IsDDD", s), Sp, Iff, Sp, Parenthesized(
            Seq(FinsetCall("Nonempty", s), Sp, Land, Sp, s, Sp, Neq, Sp, fullSet, Sp, Land, Sp,
                observerConditions)));
        var statement = Seq(Forall, Sp, Parenthesized(Seq(m, Comma, Sp, n, Sp, Colon, Sp, nat)), Comma, Sp,
            Forall, Sp, Parenthesized(Seq(s, Sp, Colon, Sp, finsets)), Comma, Sp,
            D(3), Sp, Leq, Sp, m, Sp, Implies, Sp, Parenthesized(characterization));

        return DocumentDefinition.Create(ScribeNode.Create(
            "A test for detour different-distance sets using cycle labels and tail heights.",
            H("Native Tadpole Observer Conditions"),
            Blocks(
                Node("tadpole-vertex", "Vertex", DescribeRole.Definition,
                    "Vertex(m,n) is Fin m ⊕ Fin n."),
                Node("tadpole-native-graph", "tadpole", DescribeRole.Definition,
                    "On Vertex(m,n), tadpole uses cycleGraph m on the left, pathGraph n on the right, "
                    + "and one edge joining labels of value zero across the two parts."),
                Node("tadpole-path-lengths", "pathLengths", DescribeRole.Definition,
                    "pathLengths(x,y) is the set of natural numbers k for which there is a native walk p "
                    + "from x to y with p.IsPath and p.length = k."),
                Node("tadpole-detour-distance", "detourDistance", DescribeRole.Definition,
                    "detourDistance(x,y) is sSup(pathLengths(x,y)) in the natural numbers."),
                Node("tadpole-cycle-distance", "cycleDistance", DescribeRole.Definition,
                    "For a,b in Fin m, cycleDistance(a,b) = max(val(a − b),val(b − a)), where the two "
                    + "subtractions are in Fin m."),
                Node("tadpole-cycle-distance-off-diagonal", "cycleDistance_eq_of_ne", DescribeRole.Theorem,
                    "For distinct a,b in Fin m, let the gap be (a.val − b.val) + (b.val − a.val) "
                    + "using natural subtraction. Then cycleDistance(a,b) = m − min(gap,m − gap)."),
                Describe.Lean(DescribeId.Create("tadpole-ddd"),
                    DeclarationHandle.Create(Owner + "IsDDD"), H("IsDDD"), StatementSource.WithoutFormula(),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(DefinitionDsl.Text(
                        "IsDDD(S) requires S.Nonempty, S ≠ Finset.univ, and unequal detourDistance values "
                        + "from every vertex outside S to each pair of distinct vertices in S."))),
                    DescribeRole.Definition),
                Node("tadpole-maximal-orders", "maximalOrders", DescribeRole.Definition,
                    "maximalOrders(m,n) consists of the natural numbers r for which some finset S in "
                    + "Vertex(m,n) satisfies Maximal IsDDD S and S.card = r."),
                Node("tadpole-cycle-depth", "cycleDepth", DescribeRole.Definition,
                    "For u in Fin m, cycleDepth(u) = cycleDistance(0,u), with the zero label in Fin m."),
                Node("tadpole-tail-height", "tailHeight", DescribeRole.Definition,
                    "For i in Fin n, tailHeight(i) = i.val + 1."),
                Node("tadpole-cycle-tie", "cycleDistance_eq_iff_add_eq", DescribeRole.Theorem,
                    "For NeZero m and x,u,v in Fin m with u ≠ v, cycleDistance(x,u) = cycleDistance(x,v) "
                    + "if and only if x + x = u + v in Fin m."),
                Node("tadpole-tail-midpoint-closed", "TailMidpointClosed", DescribeRole.Definition,
                    "For every i,j in T and k in Fin n, TailMidpointClosed(T) requires k in T when "
                    + "2 · tailHeight(k) = tailHeight(i) + tailHeight(j)."),
                Node("tadpole-observer-conditions", "ObserverConditions", DescribeRole.Definition,
                    "ObserverConditions(C,T) has five fields. For distinct u,v in C, cycle_pair_cycle "
                    + "requires each x in Fin m with x + x = u + v to belong to C. If cycleDepth(u) = "
                    + "cycleDepth(v), cycle_pair_tail requires all labels in Fin n to belong to T. "
                    + "The tail_midpoint field is TailMidpointClosed(T). For u in C and i in T, "
                    + "mixed_pair_cycle requires each x in Fin m tying them to belong to C, meaning "
                    + "cycleDistance(x,u) = cycleDepth(x) + tailHeight(i). The mixed_pair_tail field "
                    + "requires each j in Fin n with tailHeight(i) = cycleDepth(u) + 2 · tailHeight(j) "
                    + "to belong to T."),
                Node("tadpole-ddd-disjoint-sum", "isDDD_disjSum_iff", DescribeRole.Theorem,
                    "For m ≥ 3, C a finset in Fin m and T a finset in Fin n, IsDDD(disjSum(C,T)) is "
                    + "equivalent to nonemptiness and properness of disjSum(C,T) together with "
                    + "ObserverConditions(C,T)."),
                Node("tadpole-tail-heights-progression", "tail_heights_progression", DescribeRole.Theorem,
                    "For a TailMidpointClosed finset T in Fin n of cardinality at least two, there "
                    + "are natural numbers a and s with s % 2 = 1 such that a height h belongs to "
                    + "the image of T under tailHeight exactly when h = a + r · s for some r < T.card."),
                Describe.Lean(DescribeId.Create("ddd-observer-conditions"),
                DeclarationHandle.Create(Owner + "isDDD_iff_observerConditions"),
                H("Detour different-distance sets and closure under ties"),
                StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "The tadpole has a cycle of length m and a path of n edges attached at cycle "
                        + "label 0. The selected cycle and tail labels form toLeft(S) and toRight(S), "
                        + "respectively. A tail label i has positive height tailHeight(i) = i.val + 1. "
                        + "Finset.univ is the full vertex set. A detour different-distance "
                        + "set is nonempty and proper, and each vertex outside it distinguishes each "
                        + "pair of distinct selected vertices by their longest simple-path lengths. "
                        + "Equivalently, every observer that ties such a pair must belong to S.")),
                    Paragraph(DefinitionDsl.Text(
                        "The function cycleDistance(x,u) gives the longer arc length "
                        + "for distinct labels and zero on the diagonal. A cycle vertex x and a tail "
                        + "vertex at height i have distance cycleDepth(x) + i. Two tail vertices have distance "
                        + "equal to the absolute difference of their heights.")),
                    Paragraph(DefinitionDsl.Text(
                        "For a pair of distinct selected cycle labels u and v, select every cycle "
                        + "observer x with 2x ≡ u + v modulo m. If cycleDepth(u) = cycleDepth(v), select every "
                        + "tail observer. For a pair of selected tail vertices, select the tail "
                        + "observer at their midpoint whenever its height is an integer. Every "
                        + "cycle observer distinguishes distinct tail heights.")),
                    Paragraph(DefinitionDsl.Text(
                        "For a selected cycle label u and a selected tail height i, select each cycle "
                        + "observer x satisfying cycleDistance(x,u) = cycleDepth(x) + i and each tail observer of height "
                        + "j satisfying i = cycleDepth(u) + 2j. Together these five closure conditions cover "
                        + "every tie of a distinct selected pair and give both directions of the test."))),
                DescribeRole.Theorem))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula FinsetCall(string name, Formula argument) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id(name))), [argument]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);
}
