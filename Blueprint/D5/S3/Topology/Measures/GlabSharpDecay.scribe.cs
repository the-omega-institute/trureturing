using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class GlabSharpDecayDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/GlabSharpDecay.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement");
    private static Formula V(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Bound(string name, Formula type) => Par(Seq(V(name), Colon, Sp, type));
    private static Formula All(string name, Formula type) => Seq(Forall, Sp, Bound(name, type), Comma, Sp);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula Tail => Call("tail", V("a"), V("n"));
    private static Formula Term => Call("a", V("n"));

    private static Formula Threshold() => new Formula.Aligned([
        Seq(All("c", Real), D(0), Sp, Lt, Sp, V("c"), Arr, Open,
            D(3), Sp, Le, Sp, V("c"), Sp, Leftrightarrow, Sp, Open),
        Seq(All("a", Seq(Nat, Sp, To, Sp, Real)), Par(Seq(All("n", Nat), D(0), Sp, Lt, Sp, Term)), Arr,
            Call("HasSum", V("a"), D(1)), Arr, Par(Seq(All("n", Nat), Tail, Sp, Lt, Sp, Term)), Arr),
        Seq(Call("Tendsto", Seq(Bound("n", Nat), Sp, Mapsto, Sp, V("c"), Caret, Grp(V("n")), Sp, Cdot, Sp, Tail),
            Call("atTop"), Call("nhds", D(0))), Arr,
            Call("volume", Call("minkowski", D(2), Call("achievement", V("a")))), Sp, Eq, Sp, D(0), Close, Close)
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive exponential base guarantees nullity of the achievement self-sum for every qualifying series exactly when the base is at least three.",
        H("Sharp exponential decay in Głąb and Prus-Wiśniowski's Problem 13"),
        Blocks(
            Paragraph(Text("Problem 13 of arXiv:2512.17285v1 asks whether a smaller number can replace three in the first implication of Theorem 12. That implication concludes that the achievement self-sum is a Cantor set of Lebesgue measure zero. A positive-measure counterexample refutes the joint conclusion.")),
            Describe.Lean(DescribeId.Create("nullity-threshold"), DeclarationHandle.Create(Owner + "nullity_threshold"),
                H("Exact positive decay threshold for nullity"),
                StatementSource.FromAuthor(Disp(Threshold())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("HasSum a 1 asserts convergence with total one. The tail at index n is the sum of a(n+1+j) over natural j. The achievement set contains exactly the HasSum values on arbitrary subsets of the original indices. The twofold indexed Minkowski sum adds two independently chosen values from that set. Tendsto to nhds(0) along atTop means convergence to zero as the natural index tends to infinity.")),
                    Paragraph(Text("The two subseries give counts in {0,1,2} at each index. For a prefix of length n+1, let S be the sum of its weighted terms. All extensions of that prefix lie in the interval from S to S + 2 tail(a,n). The 3^(n+1) prefixes therefore cover the actual self-sum by intervals of total length at most 2 · 3^(n+1) · tail(a,n). For c at least three this bound is at most 6 · c^n · tail(a,n), which tends to zero.")),
                    Paragraph(Text("Source index k = n+1 uses the same tail. Its product c^k times the tail is c times the zero-based product, so the two limits to zero are equivalent for positive c.")),
                    Paragraph(Text("The same sequence a(n) = 2/3^(n+1) works for all real c with 0 < c < 3. Its terms are positive and sum to one. The tail at n is 1/3^(n+1), which is strictly below the term. The product c^n times the tail is (c/3)^n / 3 and tends to zero.")),
                    Paragraph(Text("Each ternary count is realized by selecting the term in exactly that many subseries. For this sequence the self-sum consists of twice the values of all ternary fractions. Every value in [0,1] has such an expansion, with the all-two expansion for one. The self-sum is [0,2] and its Lebesgue measure is two."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("glab-2025-sharp-decay"),
                    ResolutionKind.Proved)))));
}
