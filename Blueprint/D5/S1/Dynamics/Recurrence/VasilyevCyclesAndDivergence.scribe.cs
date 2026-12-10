using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Recurrence;

internal sealed class VasilyevQuestion73Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/vasilyev2026upordown");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One positive-integer set has infinitely many cycles and an orbit tending to infinity.",
        H("Vasilyev’s Question 7.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-result"),
                DeclarationHandle.Create(Module + ".vasilyev_question73"),
                H("One map with infinitely many cycles and a divergent orbit"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 7.3 in §7 of arXiv:2611.20344v2 asks, “Is there a map with infinitely many"
                        + " cycles and a divergent orbit (Theorem 4.4)?” The map is the positive-integer map of Definition 1.1,"
                        + " which uses the ceilings of 3x/2 and x/2 according to membership in the same set S."
                        + " The symbol P denotes the set of positive natural numbers.")),
                    Paragraph(Text(
                        "For each natural threshold choose a sufficiently large upper convergent s/r to"
                        + " log(3/2)/log 2. The positive deficit δ = 1 − (3/2)ʳ/2ˢ is at most 10⁻⁶. The starting"
                        + " interval [(27/25)/δ, (109/100)/δ] is above the threshold, and every integer there"
                        + " indivisible by 16 closes after r up steps and s down steps.")),
                    Paragraph(Text(
                        "A start can meet the all-up orbit during the up run only if it already belongs to that"
                        + " orbit, which excludes at most one start. For the down run, each remaining length can"
                        + " account for at most one start. For a hit at all-up index i and remaining down length k < s,"
                        + " the phase (i − i₀) − kθ lies in one translated logarithmic window, where i₀ is the first"
                        + " all-up index above the lower starting endpoint minus 1 and θ = log(2)/log(3/2)."
                        + " The endpoint k = s is counted separately. The finite bounds and the rational"
                        + " margin leave an eligible start outside both exclusions.")),
                    Paragraph(Text(
                        "Shorten each avoiding return to a cycle with disjoint up and down sources. Choose"
                        + " successively higher cycles and put their up sources together with the all-up orbit of 1"
                        + " into S. The resulting map realizes all those cycles, and its orbit from 1 tends to"
                        + " positive infinity."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("vasilyev-2026-cycles-and-divergence-question-7-3"),
                    ResolutionKind.Proved)))));

    private static Formula ResultStatement()
    {
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var s = F.Id("S");
        var map = Call("T", s);
        var positive = F.Id("P");
        var atTop = F.Id("atTop");
        var orbit = Seq(LambdaLower, Sp, Open, F.Id("k"), Colon, Sp, naturals, Close,
            Sp, Mapsto, Sp, Call("iterate", map, F.Id("k"), D(1)));
        var diverges = Call("Tendsto", orbit, atTop, atTop);
        var periodic = Call("intersection", positive, Call("periodicPts", map));
        var infinite = Call("Infinite", Call("image", Call("periodicOrbit", map), periodic));
        var subset = Seq(s, Sp, Subseteq, Sp, positive);
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("S"),
            Call("Set", naturals), new Formula.Logic(subset, FormulaLogicOperator.And,
                new Formula.Logic(diverges, FormulaLogicOperator.And, infinite)));
    }
}
