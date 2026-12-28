using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class GapSaturationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation";

    public DocumentDefinition Create()
    {
        Formula b = F.Id("b");
        Formula c = F.Id("c");
        Formula d = F.Id("d");
        Formula k = F.Id("k");
        Formula m = F.Id("m");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula tol = F.Id("tol");
        Formula u = F.Id("u");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The least common mean at which the greatest cost difference of two periodic clocks reaches the bound given by the observations, in both directions.",
            H("The mean at which the observations alone determine the greatest gap"),
            Blocks(
                Paragraph(Text("Two clocks run on one action, and every step has a positive integer charge. The starts return after p and after q steps, and both clocks have the mean charge t / d, where d divides p and q. At every step i < p + q - gcd(p, q) the accumulated charges of the two clocks differ by at most tol(i). For given d and tol, greatest(p, q, t, k, g) says that g is the greatest value, over all such pairs of clocks with states in the lowest universe, of the charge of the clock of period p after k steps minus the charge of the clock of period q.")),
                Paragraph(Text("left(k) and right(k) are the phases of the two clocks at the step k. In the graph O the two phases of an observed step i are joined in both directions with the weight tol(i), and the two initial phases are joined with the weight 0. bound(k, b) says that b is the least weight of a walk in O between left(k) and right(k). The means are written (d + x) / d with a natural number x.")),
                Law("thresholds-in-both-directions", "thresholds_in_both_directions", "One bound and a least mean for each direction",
                    All(
                        Vars(p, q, d, tol, k),
                        If(
                            And(Lt(D(0), p), Lt(D(0), q), Lt(D(0), d), C("divides", d, p), C("divides", d, q)),
                            Some(
                                Vars(b, u, w),
                                And(
                                    C("bound", k, b),
                                    All(
                                        x,
                                        If(
                                            Le(b, Times(C("quotient", C("gcd", p, q), d), x)),
                                            And(Le(u, x), Le(w, x)))),
                                    All(
                                        x,
                                        And(
                                            C("atMost", k, x, b),
                                            Same(Le(u, x), C("greatest", p, q, Plus(d, x), k, b)),
                                            Same(Le(w, x), C("greatest", q, p, Plus(d, x), k, b)))))))),
                    "atMost(k, x, b) says that for the mean (d + x) / d the charges of the two clocks after k steps differ by at most b, for every admissible pair. The numbers u and w are the least excesses at which the clock of period p, or the clock of period q, can be ahead by the full bound. The theorem does not say that they are equal.",
                    "This is Omega.Computability.ArchivePeriod.clock_gap_thresholds_both_directions."),
                Law("sufficient-condition-is-sharp", "sufficient_condition_is_sharp", "The sufficient condition cannot be weakened",
                    All(
                        Vars(p, q, d, b),
                        If(
                            And(
                                Lt(D(0), p), Lt(D(0), q), Lt(D(2), Plus(p, q)), Lt(D(0), d), C("divides", d, p),
                                C("divides", d, q)),
                            Some(
                                Vars(tol, k),
                                And(
                                    C("scaledBound", d, k, Times(d, b)),
                                    All(
                                        x,
                                        Same(
                                            C("greatest", p, q, Plus(d, x), k, b),
                                            Le(b, Times(C("quotient", C("gcd", p, q), d), x)))))))),
                    "scaledBound(d, k, d b) says that d b is the least weight of a walk between the two phases when every tolerance is multiplied by d. The tolerances and the step depend on b. When both periods are 1 the two clocks agree at every step, which is why this case is excluded.",
                    "This is Omega.Computability.ArchivePeriod.rationalGap_gcd_saturation_sharp and Omega.Computability.ArchivePeriod.greatest_gap_iff."),
                Law("threshold-from-counted-walks", "threshold_from_counted_walks", "A criterion for the least mean that uses only the observations",
                    All(
                        Vars(p, q, d, tol, k),
                        If(
                            And(Lt(D(0), p), Lt(D(0), q), Lt(D(0), d), C("divides", d, p), C("divides", d, q)),
                            Some(
                                Vars(b, u),
                                And(
                                    C("bound", k, b),
                                    All(
                                        x,
                                        And(
                                            Same(Le(u, x), C("greatest", p, q, Plus(d, x), k, b)),
                                            Same(
                                                Le(u, x),
                                                All(
                                                    Vars(m, c),
                                                    If(
                                                        C("walk", Times(C("gcd", p, q), m), c),
                                                        Le(
                                                            b,
                                                            Plus(
                                                                c,
                                                                Times(
                                                                    Times(C("quotient", C("gcd", p, q), d), m),
                                                                    x)))))))))))),
                    "walk(n, c) says that some walk from right(k) to left(k) uses edges of O with the total weight c and exactly n steps from a phase to the preceding phase of the same clock. The criterion does not mention the charges.",
                    "This is Omega.Computability.ArchivePeriod.fixed_rate_clock_gap_threshold_exact and Omega.Computability.ArchivePeriod.greatest_gap_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
