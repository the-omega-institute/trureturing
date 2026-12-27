using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class PrescribedMeanGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap";

    public DocumentDefinition Create()
    {
        Formula b = F.Id("b");
        Formula d = F.Id("d");
        Formula g = F.Id("g");
        Formula k = F.Id("k");
        Formula O = F.Id("O");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula t = F.Id("t");
        Formula tol = F.Id("tol");
        Formula x = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The greatest directed cost difference of two periodic clocks with a common mean and observed tolerances, as a least walk weight, with bounds from the mean.",
            H("Clocks with a prescribed mean and observed tolerances"),
            Blocks(
                Paragraph(Text("Two clocks run on one action, and every step has a positive integer charge. The starts return after p and after q steps, and both clocks have the mean charge t / d, where d divides p and q. At every step i < p + q - gcd(p, q) the accumulated charges of the two clocks differ by at most tol(i). For given d and tol, greatest(p, q, t, k, g) says that g is the greatest value, over all such pairs of clocks with states in the lowest universe, of the charge of the clock of period p after k steps minus the charge of the clock of period q.")),
                Paragraph(Text("left(k) and right(k) are the phases of the two clocks at the step k, the remainders of k modulo p and modulo q. In the graph G(t) the two phases of an observed step i are joined in both directions with the weight tol(i), and the two initial phases are joined with the weight 0. The phase at the step i + 1 also has an edge to the phase of the same clock at the step i, with the weight floor((i + 1) t / d) - floor(i t / d) - 1. In the graph O only the observed pairs are joined, and the two initial phases are one vertex.")),
                Law("greatest-gap-is-least-walk-weight", "greatest_gap_is_least_walk_weight", "The greatest gap is the least weight of a walk",
                    All(
                        Vars(p, q, d, t, tol, k),
                        If(
                            And(
                                Lt(D(0), p), Lt(D(0), q), Lt(D(0), d), Le(d, t), C("divides", d, p),
                                C("divides", d, q)),
                            Some(
                                g,
                                And(
                                    C("greatest", p, q, t, k, g),
                                    Eq(C("leastWeight", C("G", t), C("right", k), C("left", k)), g))))),
                    "The walks lead from the phase of the second clock to the phase of the first. The condition d <= t is needed because every charge is at least 1.",
                    "This is Omega.Computability.ArchivePeriod.exists_greatest_gap."),
                Law("greatest-gap-between-excess-and-bound", "greatest_gap_between_excess_and_bound", "The greatest gap lies between the excess of the mean and the bound of the observations",
                    All(
                        Vars(p, q, d, tol, k),
                        If(
                            And(Lt(D(0), p), Lt(D(0), q), Lt(D(0), d), C("divides", d, p), C("divides", d, q)),
                            Some(
                                b,
                                And(
                                    Eq(C("leastWeight", O, C("left", k), C("right", k)), b),
                                    All(
                                        x,
                                        Some(
                                            g,
                                            And(
                                                C("greatest", p, q, Plus(d, x), k, g), Le(C("min", x, b), g),
                                                Le(g, b)))))))),
                    "The number b depends on the periods, the tolerances and the step, and not on the mean (d + x) / d. For x at least b the greatest gap equals b.",
                    "This is Omega.Computability.ArchivePeriod.fixed_rate_clock_gap_saturates_at_fractional_threshold and Omega.Computability.ArchivePeriod.greatest_gap_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
