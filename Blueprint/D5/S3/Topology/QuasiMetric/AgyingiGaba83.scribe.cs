using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuasiMetric;

internal sealed class AgyingiGaba83Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/agyingigaba2026problem83");

    private static Formula V(string name) => F.Id(name);

    private static Formula Equivalence(string condition) =>
        Seq(Call("SeqConvergence", V("Q")), Sp, Iff, Sp, Call(condition, V("Q")));

    private static Formula OrbitConclusion() => new Formula.Aligned([
        Seq(Call("SeqConvergence", V("Q")), Sp, Longrightarrow, Sp,
            Forall, Sp, V("T"), Comma, Sp, V("a"), Comma, Sp,
            Call("Nonexpansive", V("T")), Sp, Longrightarrow, Sp,
            V("a"), Sp, Leq, Sp, Call("T", V("a")), Sp, Longrightarrow),
        Seq(Call("Bounded", V("O")), Sp, Longrightarrow, Sp, Exists, Sp, V("s"),
            Comma, Sp, Call("IsLUB", V("O"), V("s")), Sp, Land, Sp,
            Call("SymmConverges", V("x"), V("s")), Sp, Land, Sp,
            Call("IsLeast", V("F"), V("s")))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six conditions of Agyingi–Gaba Theorem 6.5 extend to possibly unbounded spaces.",
        H("Bounded Smyth completeness and nonexpansive iteration"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agyingi-gaba-83-unbounded-equivalence"),
                DeclarationHandle.Create("D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3"),
                H("The unbounded analogue in Problem 8.3"),
                StatementSource.FromAuthor(
                    Disp(new Formula.Aligned([
                        Equivalence("BoundedSmyth"),
                        Equivalence("DirectedConvergence"),
                        Equivalence("PreservesDirected"),
                        Equivalence("PreservesSeq"),
                        Equivalence("BoundedYonedaContinuous"),
                        Equivalence("YonedaContinuous"),
                        OrbitConclusion()
                    ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Problem 8.3 of arXiv:2611.32417v2 asks for the unbounded analogue "
                        + "of the numbered six-condition Theorem 6.5. The q-hyperconvex T₀ space Q has "
                        + "a finite nonnegative real-valued directed distance with the triangle "
                        + "inequality and a partial order given by the zero relation. "
                        + "The double-ball intersection property quantifies over sets of center "
                        + "and radii triples, which represent indexed families by taking their range. "
                        + "Boundedness means a common upper bound for both orders of the distance.")),
                    Paragraph(Text(
                        "SeqConvergence requires every bounded increasing sequence to converge "
                        + "symmetrically to its ambient supremum. BoundedSmyth requires symmetric "
                        + "convergence of every bounded left K-Cauchy net over a nonempty directed preorder. DirectedConvergence "
                        + "requires every nonempty bounded directed subset to converge as its own "
                        + "net to its ambient supremum. PreservesDirected and PreservesSeq require "
                        + "every nonexpansive self-map to preserve each existing ambient supremum "
                        + "of a nonempty directed subset and of an increasing natural sequence, respectively.")),
                    Paragraph(Text(
                        "For a nonempty directed subset with supremum s, choose a member a. "
                        + "The cofinal tail above a lies between a and s and has diameter at most "
                        + "the directed distance from s to a. This tail has supremum s, and its "
                        + "nonexpansive image is cofinal in the full image by monotonicity. "
                        + "An increasing sequence with supremum s is bounded between its first term and s.")),
                    Paragraph(Text(
                        "YonedaContinuous requires every nonexpansive self-map to preserve Yoneda "
                        + "limits of left K-Cauchy nets over nonempty directed preorders. "
                        + "BoundedYonedaContinuous imposes a boundedness hypothesis on those nets. "
                        + "The equivalent unrestricted clause applies because any left K-Cauchy net with a Yoneda "
                        + "limit has a bounded tail. The bounded-supremum and copower formulas are "
                        + "proved from the double-ball property, following Theorem 3.1 and Proposition 3.3.")),
                    Paragraph(Text(
                        "In the orbit conclusion, T is a nonexpansive self-map, x is the sequence "
                        + "of iterates of T at a, O is its range, and F is the set of fixed points of "
                        + "T above a. The limit s is the ambient supremum of O and least in F. "
                        + "The hypothesis that a is postfixed supplies monotonicity of the orbit."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("agyingi-gaba-2026-problem-8-3"), ResolutionKind.Proved)))));
}
