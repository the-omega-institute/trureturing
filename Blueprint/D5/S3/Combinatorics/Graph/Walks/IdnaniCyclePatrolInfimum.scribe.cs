using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class IdnaniCyclePatrolInfimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/idnani2026cyclepatrol");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent Bernoulli steps on a cycle have a sharp expected first-cover-time infimum.",
        H("The expected cover-time infimum on a cycle"),
        Blocks(
            Definition("path", "Path", "Directions of the walk",
                "A Path is a function from natural times to Bool. True gives a clockwise step of +1 and false a counterclockwise step of −1."),
            Definition("schedule", "Schedule", "Clockwise step schedule",
                "A Schedule is a function from natural times to the closed real unit interval."),
            Definition("law", "law", "Independent directions with specified probabilities",
                "For every Schedule p, law(p) is the countable product of the Bernoulli measures on Bool with true probability p(t) at each time t."),
            Definition("cover-time", "coverTime", "First time all vertices are visited",
                "For a natural n and a Path, the walk starts at 0 in ZMod(n + 3). The cover time is the least natural time t at which every residue has occurred as a position at some time j ≤ t. It is represented by an extended nonnegative real and equals infinity when the walk never covers."),
            Definition("expected", "expected", "Expected first-cover time",
                "For a natural n and a Schedule p, expected(n,p) is the nonnegative Lebesgue integral of coverTime(n,·) against law(p)."),
            Definition("admissible", "Admissible", "Admissible schedules",
                "A Schedule p is admissible when there exists a real c > 0 such that c ≤ p(t) ≤ 1 − c for every natural t. The margin c belongs to the schedule."),
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Module + "result"),
                H("Finite expectations and their unattained infimum"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each natural n, every admissible schedule on the cycle of n + 3 vertices "
                        + "has finite expectation strictly greater than n + 2. The greatest lower bound "
                        + "of the set of these expectations is n + 2.")),
                    Paragraph(Text(
                        "A block of n + 2 clockwise steps covers from every starting vertex. Disjoint blocks "
                        + "give a geometric tail bound. A reversal in the first pair of steps has positive "
                        + "probability and repeats the start, so it forces at least one step beyond n + 2. "
                        + "Admissible constant schedules with clockwise probability tending to 1 make "
                        + "their geometric upper bounds tend to n + 2."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("idnani-2026-cycle-patrol-speed"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock.Describe Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula e = F.Id("e");
        Formula naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        Formula extended = F.Seq(F.Overline, F.Grp(F.Mathbb, F.Grp(F.Id("R"))),
            F.Underscore, F.Grp(F.Ge, F.D(0)));
        Formula schedule = F.Seq(F.Operatorname, F.Grp(F.Id("Schedule")));
        Formula mean = Call("expected", n, p);
        Formula lower = Parenthesized(F.Seq(n, F.Plus, F.D(2), F.Colon, F.Sp, extended));
        Formula finiteStrict = F.Seq(mean, F.Lt, F.Infty, F.Sp, F.Land, F.Sp,
            lower, F.Lt, mean);
        Formula allSchedules = Parenthesized(F.Seq(
            Bound(F.Forall, p, schedule), Call("Admissible", p),
            F.Sp, F.Rightarrow, F.Sp, Parenthesized(finiteStrict)));
        Formula expectationSet = F.Seq(F.Left, F.OpenBrace, e, F.Colon, F.Sp, extended,
            F.Sp, F.Mid, F.Sp, Bound(F.Exists, p, schedule),
            Call("Admissible", p), F.Sp, F.Land, F.Sp, mean, F.Eq, e,
            F.Right, F.CloseBrace);
        return F.Disp(F.Seq(Bound(F.Forall, n, naturals), allSchedules, F.Sp, F.Land,
            F.Sp, Call("IsGLB", expectationSet, lower)));
    }

    private static Formula Bound(Formula quantifier, Formula name, Formula type) =>
        F.Seq(quantifier, F.Sp, name, F.Colon, F.Sp, type, F.Comma, F.Sp);

    private static Formula Parenthesized(Formula value) => F.Seq(F.Open, value, F.Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(F.Id(name))), [.. arguments]);
}
