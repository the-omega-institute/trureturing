using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class TailPrefixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite sum of products computes the length of the passing tail prefix.",
        H("The Longest Passing Tail Prefix"),
        Blocks(
            Node("tadpole-progression-height", "height", DescribeRole.Definition,
                "For natural numbers a,s,k, height(a,s,k) = a + k · s."),
            Node("tadpole-progression-bound", "heightBound", DescribeRole.Definition,
                "For natural numbers n,a,s, heightBound(n,a,s) = 1 + Nat.div(n − a,s), using natural "
                + "subtraction and division."),
            Node("tadpole-progression-bound-spec", "index_lt_heightBound_iff", DescribeRole.Theorem,
                "If 1 ≤ a ≤ n and 0 < s, then k < heightBound(n,a,s) exactly when "
                + "1 ≤ height(a,s,k) ≤ n."),
            Node("tadpole-selected-tail", "selectedTail", DescribeRole.Definition,
                "selectedTail(n,a,s,L) filters the labels i in Fin n to those whose i.val + 1 "
                + "belongs to the image of Finset.range(L) under height(a,s)."),
            Node("tadpole-selected-tail-membership", "mem_selectedTail_iff", DescribeRole.Theorem,
                "A label i in Fin n belongs to selectedTail(n,a,s,L) if and only if some k < L "
                + "satisfies i.val + 1 = height(a,s,k)."),
            Node("tadpole-selected-tail-zero", "selectedTail_zero", DescribeRole.Theorem,
                "selectedTail(n,a,s,0) is empty for all natural n,a,s."),
            Node("tadpole-mixed-cycle-test", "CycleTest", DescribeRole.Definition,
                "For C a finset in Fin m, CycleTest(C,D,R,i) requires D(x,u) ≠ R(x) + i for every "
                + "u in C and x in Fin m outside C. Here D is a two-label and R a one-label "
                + "natural-valued function."),
            Node("tadpole-mixed-tail-test", "TailTest", DescribeRole.Definition,
                "TailTest(a,s,R,i) requires that if R < i and i % 2 = R % 2, then R + 2a ≤ i "
                + "and 2s divides i − R − 2a, with natural-number arithmetic."),
            Node("tadpole-mixed-tests", "MixedTests", DescribeRole.Definition,
                "MixedTests(C,D,R,a,s,i) requires both CycleTest(C,D,R,i) and TailTest(a,s,R(u),i) "
                + "for every u in C."),
            Node("tadpole-prefix-observer-tests", "mixedTests_on_prefix_iff", DescribeRole.Theorem,
                "If 1 ≤ a ≤ n, 0 < s and L ≤ heightBound(n,a,s), every k < L passes MixedTests "
                + "at height(a,s,k) exactly when both mixed observer conditions hold. For each u in C "
                + "and i in selectedTail(n,a,s,L), any x in Fin m with D(x,u) = R(x) + (i.val + 1) "
                + "must belong to C, and any j in Fin n with i.val + 1 = R(u) + 2 · (j.val + 1) "
                + "must belong to selectedTail(n,a,s,L)."),
            Node("tadpole-first-failure", "firstFailure", DescribeRole.Definition,
                "For a decidable predicate pass on the naturals, firstFailure(N,pass) is Finset.min′ "
                + "of the failing indices in Finset.range(N) together with the sentinel N."),
            Node("tadpole-longest-prefix", "longestPrefix", DescribeRole.Definition,
                "longestPrefix(C,D,R,n,a,s) is firstFailure with bound heightBound(n,a,s) and "
                + "predicate k ↦ MixedTests(C,D,R,a,s,height(a,s,k))."),
            Node("tadpole-longest-prefix-spec", "longestPrefix_spec", DescribeRole.Theorem,
                "The length returned by longestPrefix is at most heightBound(n,a,s). All earlier "
                + "indices pass the mixed tests, and the index at that length fails if it is "
                + "below heightBound(n,a,s)."),
            Node("tadpole-longest-prefix-upper-test", "le_longestPrefix_iff", DescribeRole.Theorem,
                "L ≤ longestPrefix(C,D,R,n,a,s) exactly when L ≤ heightBound(n,a,s) and every "
                + "index k < L passes MixedTests(C,D,R,a,s,height(a,s,k))."),
            Describe.Lean(
                DescribeId.Create("tadpole-tail-prefix-sum-product"),
                DeclarationHandle.Create(Owner + "longestPrefix_eq_sum_prod"),
                H("Counting the consecutive passing indices"),
                StatementSource.FromAuthor(Disp(PrefixFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Fix a set C of cycle labels in Fin m, a function D from pairs of labels to natural "
                        + "numbers, and a natural-valued function R on cycle labels. For natural n, a and s, "
                        + "set N = 1 + (n − a) / s using natural-number subtraction and division. At "
                        + "height h = a + ks let P(k) indicate that both mixed tests pass. The cycle test "
                        + "requires D(x,u) ≠ R(x) + h for every u in C and x outside C. The tail test "
                        + "requires h ≥ R(u) + 2a and 2s to divide h − R(u) − 2a for every u in C for "
                        + "which h exceeds R(u) and has the same parity as R(u).")),
                    Paragraph(DefinitionDsl.Text(
                        "The prefix length is the sum over 0 ≤ j < N of the product of P(k) over "
                        + "0 ≤ k ≤ j. If the first failure is at index L, the product is one exactly "
                        + "for j < L, since every later product includes the failing factor. If every "
                        + "test passes, all N products contribute one. When 1 ≤ a ≤ n and s > 0, "
                        + "the bound N counts the progression terms of heights from 1 through n."))),
                DescribeRole.Theorem))));

    private static Formula PrefixFormula()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var m = F.Id("m");
        var n = F.Id("n");
        var a = F.Id("a");
        var s = F.Id("s");
        var c = F.Id("C");
        var distance = F.Id("D");
        var depth = F.Id("R");
        var j = F.Id("j");
        var k = F.Id("k");
        var fin = Call("Fin", m);
        var test = Call("MixedTests", c, distance, depth, a, s, Call("height", a, s, k));
        var prefixProduct = Over(Prod, k, Add(j, D(1)), Call("ite", test, D(1), D(0)));
        var equation = Equal(Call("longestPrefix", c, distance, depth, n, a, s),
            Over(Sum, j, Call("heightBound", n, a, s), prefixProduct));
        return All(m, nat, All(c, Call("Finset", fin),
            All(distance, new Formula.TypeArrow(fin, new Formula.TypeArrow(fin, nat)),
                All(depth, new Formula.TypeArrow(fin, nat),
                    All(Seq(n, Comma, Sp, a, Comma, Sp, s), nat, equation)))));
    }

    private static Formula Over(Formula op, Formula index, Formula bound, Formula body)
    {
        var range = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id("range"))), [bound]);
        return Seq(new Formula.Subscript(op, Seq(index, Sp, InMacro, Sp, range)), Sp, body);
    }

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(variable, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);
}
