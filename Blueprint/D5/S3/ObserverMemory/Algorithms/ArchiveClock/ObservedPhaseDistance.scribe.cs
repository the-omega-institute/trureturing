using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class ObservedPhaseDistanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/ObservedPhaseDistance";

    public DocumentDefinition Create()
    {
        Formula f = F.Id("f");
        Formula g = F.Id("g");
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula r = F.Id("r");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The largest difference of two periodic integer sequences at a tick, from bounds observed in the first p + q - gcd p q ticks.",
            H("Two periodic sequences observed over a finite window"),
            Blocks(
                Paragraph(Text("p and q are positive natural numbers. The phases of a sequence of period p are the remainders modulo p, and likewise for q; the phases of the two sequences are different vertices of a graph. An edge joins the two phases of each tick k < p + q - gcd(p, q). left(k) and right(k) are the phases of the two sequences at the tick k.")),
                Law("greatest-difference-at-tick", "greatest_difference_at_tick", "The greatest difference is the distance of the phases times the tolerance",
                    All(
                        Vars(p, q, k, r),
                        If(
                            And(Lt(D(0), p), Lt(D(0), q)),
                            Some(
                                n,
                                And(
                                    Eq(C("distance", C("left", k), C("right", k)), n),
                                    All(
                                        Vars(f, g),
                                        If(
                                            C("admissible", f, g, r),
                                            Le(C("abs", Minus(C("f", k), C("g", k))), Times(n, r)))),
                                    Some(
                                        Vars(f, g),
                                        And(
                                            C("admissible", f, g, r),
                                            Eq(C("abs", Minus(C("f", k), C("g", k))), Times(n, r)))))))),
                    "distance(left(k), right(k)) = n says that a shortest walk between the two phases has n edges; such a walk exists at every tick. admissible(f, g, r) says that f and g are integer sequences with the periods p and q, not necessarily the least ones, that differ by at most r at every tick of the window.",
                    "This is Omega.Computability.ArchivePeriod.observedPhase_exact_periodic_gap."))));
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
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
