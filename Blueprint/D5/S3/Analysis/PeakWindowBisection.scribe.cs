using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class PeakWindowBisectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/PeakWindowBisection";

    public DocumentDefinition Create()
    {
        Formula vd = F.Id("d");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vno = F.Id("no");
        Formula vy = F.Id("y");
        Formula vyes = F.Id("yes");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A window whose reported sum of peaks stays below 8/5 with its error holds at most one occurrence, and halving with given levels ends with a cover or a refused window.",
            H("Halving an interval until every window holds at most one occurrence"),
            Blocks(
                Paragraph(Text("The interval from 0 to w is cut into 2^d closed windows of equal length, numbered from zero, and in(y, d, k) says that the position y lies in the window k of level d. The peak of height h at the horizontal distance x has the value h^2/(h^2 + x^2). sum(d, k) adds the peaks of the n occurrences y(0), ..., y(n - 1) at the centre of the window k, with its length as the height.")),
                Paragraph(Text("rep(d, k) is a rational report and err(d, k) its error bound. run(m, d, k) accepts the window k of level d by the given test ok, or else halves it as long as one of the m levels remains and requires both halves to succeed. yes and no are its two answers. All positions are integers and w is not zero.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("at-most-one-occurrence", "at_most_one_occurrence", "A small report excludes two occurrences",
                    All(Vars(vd, vk), If(And(Le(C("sum", vd, vk), Plus(C("rep", vd, vk), C("err",
                        vd, vk))), Lt(Plus(C("rep", vd, vk), C("err", vd, vk)), Frac(D(8), D(5)))),
                        All(Vars(vi, vj), If(And(Lt(vi, vn), Lt(vj, vn), C("in", C("y", vi), vd, vk),
                        C("in", C("y", vj), vd, vk)), Eq(vi, vj))))),
                    "Occurrences are counted by their number, so equal positions count separately. The report must be valid up to its error bound.",
                    "This is Omega.WindowBisection.atMostOne_of_report."),
                Law("halving-ends-with-cover-or-refusal", "halving_ends_with_cover_or_refusal", "The halving always ends with an answer",
                    All(Vars(vm, vd, vk), And(If(Eq(C("run", vm, vd, vk), vyes), All(vy, If(C("in",
                        vy, vd, vk), Some(Vars(vi, vj), And(Le(vd, vi), Le(vi, Plus(vd, vm)), C("ok",
                        vi, vj), C("in", vy, vi, vj)))))), If(Eq(C("run", vm, vd, vk), vno), Some(vj,
                        And(Not(C("ok", Plus(vd, vm), vj)), Le(Times(Pow(D(2), vm), vk), vj), Lt(vj,
                        Times(Pow(D(2), vm), Plus(vk, D(1))))))))),
                    "The windows j with 2^m k <= j < 2^m (k + 1) of level d + m are those into which the window k of level d is cut. The answer no does not claim that a window holds a repeated position.",
                    "This is Omega.WindowBisection.certify_cases."),
                Law("successful-run-excludes-repetition", "successful_run_excludes_repetition", "A successful run excludes repetition",
                    If(And(All(Vars(vd, vk), Le(C("sum", vd, vk), Plus(C("rep", vd, vk), C("err",
                        vd, vk)))), All(Vars(vd, vk), If(C("ok", vd, vk), Lt(Plus(C("rep", vd, vk),
                        C("err", vd, vk)), Frac(D(8), D(5)))))), All(vm, If(Eq(C("run", vm, D(0),
                        D(0)), vyes), All(Vars(vi, vj), If(And(Lt(vi, vn), Lt(vj, vn), C("in", C("y",
                        vi), D(0), D(0)), Eq(C("y", vi), C("y", vj))), Eq(vi, vj)))))),
                    "The run starts with the whole interval, which is the window 0 of level 0.",
                    "This is Omega.WindowBisection.no_repetition_of_certify."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
