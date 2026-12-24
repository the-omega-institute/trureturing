using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class CommonRealDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/CommonReal";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("I"), j = F.Id("J"), k = F.Id("K"), r = F.Id("r"), a = F.Id("a"), b = F.Id("b"), m = F.Id("m"), e = F.Id("e");
        Formula frameI = And(C("nested", i), C("ordered", i)),
            frameK = And(C("nested", k), C("ordered", k));
        Formula narrow = All(e, If(Lt(D(0), e), Some(m, Lt(Minus(C("upper", j, m), C("lower", j, m)), e))));
        Formula unique = Grp(Seq(Open, Exists, Bang, Sp, r, Comma, Sp, C("liesIn", r, j), Close));
        Formula transfer = All(Vars(i, k), If(And(frameI, frameK),
            If(And(C("overlap", i, j), C("overlap", j, k)), C("overlap", i, k))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Rational streams that keep their bounds overlap pairwise iff they share a real.",
            H("The real number of a rational interval stream"),
            Blocks(
                Paragraph(Text("The streams here have rational endpoints. As in the module on levelwise overlap, nested means that later intervals lie inside earlier ones; keeps(I) means that every strict bound given by an endpoint of I holds for all endpoints of the same kind from some later level on, as it does for nested streams; ordered means that each lower endpoint is at most the upper endpoint of the same interval, and overlap(I, J) means that the intervals of I and J meet at every level. For a real number r, liesIn(r, J) says that r belongs to every interval of J.")),
                Law("rational-streams-common-real", "overlap_iff_common_real", "Overlap means a common real number",
                    If(All(a, C("keeps", C("I", a))),
                        Same(All(Vars(a, b), C("overlap", C("I", a), C("I", b))),
                            Some(r, All(a, C("liesIn", r, C("I", a)))))),
                    "Here I(a) is a stream for each index a, and the indices form an arbitrary type. Overlap of a stream with itself says that its endpoints are ordered, so this need not be assumed separately.",
                    "Every lower endpoint of every stream is at most every upper endpoint of every stream: a rational number strictly inside a gap would, by the kept bounds, separate the two streams at some later level, against their overlap. The supremum of all lower endpoints therefore lies in all intervals. Conversely, a common real number separates each lower endpoint from each upper endpoint. The widths play no role: a stream closes in on a point or on a real interval, and overlap records that these limits share a point. When each stream determines a single real number, overlap is equality of those numbers."),
                Law("rational-stream-single-real", "shrinking_tfae", "Vanishing width, one real number, transitivity",
                    All(j, If(And(C("keeps", j), C("ordered", j)), And(Same(narrow, unique), Same(unique, transfer)))),
                    "Here e ranges over the positive rational numbers, and the first condition asks for one level of width below each e. If it holds, J traps no pair of rationals x < y: a trapped pair would be trapped at every level, and some interval is narrower than y − x. The criterion for middle streams then gives transitivity. If two different real numbers lay in all intervals of J, two rationals strictly between them would be trapped, so transitivity leaves only one real number. Finally suppose the width is always at least some e > 0 and let L be the supremum of the lower endpoints. The kept bounds place every upper endpoint at or above L + e, so L and L + e both lie in all intervals.",
                    "Keeping the bounds cannot be omitted. The stream that alternates between [0, 1] and [2, 3] keeps width one and has no real number in common to all its intervals, yet it traps no pair x < y, so overlap is transitive through it. The order of the endpoints cannot be omitted either: the constant stream with lower endpoint 1 and upper endpoint 0 has negative width and overlap is transitive through it, but no real number lies in its intervals. The constant stream [0, 1] satisfies none of the three conditions. These examples are not formalized here."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, Formula second) => Seq(first, Comma, Sp, second);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
