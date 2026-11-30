using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AtomlessDivisibilityDocument : IScribeDocumentDefinition
{
    private static Formula V(string name) => F.Id(name);
    private static Formula All(string name, Formula type) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp);
    private static Formula Some(string name, Formula type) =>
        Seq(Exists, Sp, V(name), Colon, Sp, type, Comma, Sp);
    private static Formula Sets => Call("Set", V("X"));
    private static Formula M(string name) => Call("MeasurableSet", V(name));
    private static Formula Mass(string name) => Call("mu", V(name));
    private static Formula Sub(string left, string right) =>
        Seq(V(left), Sp, Subseteq, Sp, V(right));
    private static Formula Lt(Formula left, Formula right) => Seq(left, Sp, F.Lt, Sp, right);

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(All("X", Seq(V("Type"), Underscore, Grp(V("u")))),
            OpenBracket, Call("MeasurableSpace", V("X")), CloseBracket),
        Seq(All("mu", Call("Measure", V("X"))), All("s", Sets)),
        Seq(M("s"), Sp, Rightarrow, Sp, Lt(Mass("s"), Infty), Sp, Rightarrow),
        Seq(Open, All("U", Sets), M("U"), Sp, Rightarrow, Sp, Sub("U", "s"),
            Sp, Rightarrow, Sp, Lt(D(0), Mass("U")), Sp, Rightarrow),
        Seq(Some("v", Sets), M("v"), Sp, Land, Sp, Sub("v", "U"), Sp, Land,
            Sp, Lt(D(0), Mass("v")), Sp, Land, Sp, Lt(Mass("v"), Mass("U")),
            Close, Sp, Rightarrow),
        Seq(All("a", V("ENNReal")), V("a"), Sp, Leq, Sp, Mass("s"), Sp, Rightarrow),
        Seq(Some("t", Sets), M("t"), Sp, Land, Sp, Sub("t", "s"), Sp, Land,
            Sp, Mass("t"), Sp, Eq, Sp, V("a"))
    ]));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact measurable subdivision of a finite set with local atomlessness.",
        H("Divisibility of finite atomless measurable sets"),
        Blocks(
            Paragraph(Text("Let X be an arbitrary type in universe u, equipped with an arbitrary measurable space, "
                + "and let mu be any measure on X. ENNReal denotes the extended nonnegative real numbers, including infinity. "
                + "For a measurable set s of finite measure, assume that each positive measurable subset U of s "
                + "contains a measurable subset v with 0 < mu(v) < mu(U). "
                + "This is atomlessness on the finite carrier s; vanishing measure of singleton sets alone does not suffice.")),
            Describe.Lean(DescribeId.Create("atomless-finite-set-divisibility"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AtomlessDivisibility.exists_measurable_subset_measure_eq"),
                H("Every prescribed mass is attained"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/fremlin2016atomless")),
                Blocks(
                    Paragraph(Text("For every a in ENNReal with a <= mu(s), there is an actual measurable subset t of s "
                        + "whose measure equals a. Finiteness of mu(s) makes every admissible a finite. "
                        + "The conclusion includes a = 0 and a = mu(s), and allows s and X to be empty. "
                        + "No ambient finiteness, semifiniteness, sigma-finiteness, completeness, topology, "
                        + "or nonempty-carrier hypothesis is required.")),
                    Paragraph(Text("Fremlin's Measure Theory, volume 2, 215D proves the finite-set divisibility theorem "
                        + "by the exhaustion principle 215A(c). Its splitting argument stays inside the original finite set, "
                        + "which gives the local hypothesis stated here. This is a formalization of that known theorem.")),
                    Paragraph(Text("First consider the infimum of the positive masses of measurable subsets of a positive set U. "
                        + "If that infimum were positive, a set of mass less than twice the infimum could be split into two "
                        + "positive measurable parts. Each part would have at least the infimum mass, a contradiction. "
                        + "Thus U contains positive pieces below every positive mass bound.")),
                    Paragraph(Text("Starting from the empty set, enlarge a measurable subset while keeping its mass at most a. "
                        + "At each step choose a disjoint addition with mass at least half the supremum of all admissible additions. "
                        + "The increasing union t is measurable and has mass at most a by continuity from below. "
                        + "If its mass were smaller, a positive piece w in s minus t would fit within the remaining budget. "
                        + "It would be admissible at every stage, forcing each stage's addition to have mass at least mu(w)/2. "
                        + "Taking the supremum of stage masses gives mu(t) + mu(w)/2 <= mu(t), "
                        + "contradicting finite mass and positivity."))),
                DescribeRole.Theorem))));
}
