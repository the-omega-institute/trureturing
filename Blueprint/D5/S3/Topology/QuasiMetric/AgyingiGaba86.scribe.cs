using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuasiMetric;

internal sealed class AgyingiGaba86Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/QuasiMetric/AgyingiGaba86.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/agyingigaba2026problem86");
    private static Formula V(string name) => F.Id(name);
    private static Formula X => V("X");
    private static Formula SmallType => Seq(Operatorname, Grp(V("Type")), Underscore, Grp(D(0)));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula FixedSet => Call("Fix", V("f"));
    private static Formula Arrow => Seq(Sp, Longrightarrow, Sp);
    private static Formula Universal(params Formula[] variables) =>
        Seq(Forall, Sp, Grp(variables), Comma, Sp);

    private static Formula Claim() => new Formula.Aligned([
        Seq(Universal(X, Colon, Sp, SmallType),
            Universal(Open, Call("CompleteLattice", X), Close),
            Universal(V("d"), Colon, Sp, X, Sp, Times, Sp, X, Sp, To, Sp, Real)),
        Seq(Call("BoundedT0", V("d")), Arrow, Open, Universal(V("x"), Comma, V("y"), Sp, InMacro, Sp, X),
            Call("d", V("x"), V("y")), Eq, D(0), Sp, Iff, Sp, V("x"), Sp, Leq, Sp, V("y"), Close, Arrow),
        Seq(Call("QHyperconvex", V("d")), Arrow, Universal(V("f"), Colon, Sp, X, Sp, To, Sp, X)),
        Seq(Open, Universal(V("x"), Comma, V("y"), Sp, InMacro, Sp, X),
            Call("d", Call("f", V("x")), Call("f", V("y"))), Sp, Leq, Sp, Call("d", V("x"), V("y")),
            Close, Arrow),
        Seq(Call("CompleteAmbientSublattice", FixedSet), Arrow,
            Call("QAdmissible", V("d"), FixedSet))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate swap on the directed unit square refutes the converse in Agyingi–Gaba Problem 8.6.",
        H("A fixed complete sublattice can fail ambient q-admissibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agyingi-gaba-86-converse"),
                DeclarationHandle.Create(Owner + "Converse"),
                H("The converse about admissibility of a fixed complete sublattice"),
                StatementSource.FromAuthor(
                    Disp(Seq(V("Converse"), Sp, Iff, Sp, Open, Claim(), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Problem 8.6 asks for a characterization of the fixed sets that are sublattices "
                        + "and singles out the converse to the sufficiency of ambient q-admissibility. "
                        + "Converse formalizes that implication for nonexpansive self-maps.")),
                    Paragraph(Text(
                        "The claim ranges over carriers in Type 0. The order is the complete lattice "
                        + "order on X and is identified with the zero relation of d.")),
                    Paragraph(Text(
                        "BoundedT0 means nonnegativity, zero self-distance, the directed triangle "
                        + "inequality, equality when both directed distances vanish, and one real "
                        + "upper bound for all distances. Fix(f) is the set of x satisfying f(x) = x. "
                        + "CompleteAmbientSublattice requires the ambient supremum and infimum of "
                        + "every subset of Fix(f) to lie in Fix(f), including the empty subset. "
                        + "In particular, this includes the nonempty bounded subsets considered "
                        + "in Proposition 3.11.")),
                    Paragraph(Text(
                        "A double ball with center c and forward and backward radii r and s consists "
                        + "of the points z with d(c,z) at most r and d(z,c) at most s. QHyperconvex "
                        + "takes center families with two independent "
                        + "nonnegative real radii r(j) and s(j) at each center. If every ordered pair "
                        + "satisfies d(c(j),c(k)) at most r(j) + s(k), all the double balls meet. "
                        + "QAdmissible means the set equals an intersection of ambient double balls "
                        + "with independently chosen nonnegative real radii. An arbitrary indexed "
                        + "family is represented by the range of j ↦ (c(j), r(j), s(j)). The subtype "
                        + "of triples in this range lies in Type 0 for a Type 0 carrier. Surjectivity "
                        + "onto the range preserves radius nonnegativity, every ordered-pair inequality "
                        + "and every common ball point. Each set of triples indexes a family by its "
                        + "three projections, including the empty family."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("agyingi-gaba-86-converse-refutation"),
                DeclarationHandle.Create(Owner + "problem8_6_converse_false"),
                H("The converse fails in the directed unit square"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, V("Converse")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the real unit square of Example 4.9 with the maximum of the positive "
                        + "coordinate differences from x to y. The proof identifies the two positions "
                        + "of the ordinal-two cube from the formalization of Problem 8.2 with the two "
                        + "coordinates of the square. The cube's coordinate supremum is then the "
                        + "maximum of the two entries, and the coordinatewise orders agree. This "
                        + "transfers the quasi-metric laws, the specialization order and "
                        + "q-hyperconvexity for arbitrary families. The diameter is one, attained from "
                        + "(1,1) to (0,0). This real square is a Type 0 carrier, so it also refutes "
                        + "the universal converse among all bounded q-hyperconvex spaces.")),
                    Paragraph(Text(
                        "Swapping coordinates preserves the directed distance and fixes precisely "
                        + "the diagonal. On each diagonal subset the two projection images coincide, "
                        + "so its ambient supremum and infimum are diagonal, also for the empty subset. "
                        + "The diagonal has the directed interval distance. Copying the first coordinate "
                        + "into both entries is a nonexpansive retraction onto it, and applying that "
                        + "retraction to a common ball point gives q-hyperconvexity of the diagonal.")),
                    Paragraph(Text(
                        "Any double ball containing the diagonal contains both opposite corners. "
                        + "Distance from the bottom corner to any z and from z to the top corner is "
                        + "zero. By the triangle inequality, d(c,z) is at most d(c,bottom) and d(z,c) "
                        + "is at most d(top,c). Thus every such ball fills the square. Every candidate "
                        + "intersection contains (0,1), which is outside the diagonal."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("agyingi-gaba-2026-problem-8-6-converse"),
                    ResolutionKind.Refuted)))));
}
