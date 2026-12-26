using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class UnaryAgreementRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula r = F.Id("r");
        Formula x = F.Id("x");
        Formula step = F.Id("step");
        Formula cost = F.Id("cost");
        Formula same = F.Id("same");
        Formula claim = F.Id("claim");
        Formula paid = C("cost", x, a);
        Formula body = If(And(
                All(Vars(a, b), Same(C("same", a, b), Eq(a, b))),
                All(Vars(x, a), Grp(Seq(Open, Or(Eq(paid, D(1)), Eq(paid, D(2))), Close))),
                All(Vars(a, x), C("run", C("word", a, a), x, x, D(3))),
                Some(Vars(a, b), And(C("run", C("word", D(0), D(1)), D(0), D(0), a),
                    C("run", C("word", D(0), D(1)), D(1), D(1), b), Eq(C("minus", a, b), D(2))))),
            Some(r, C("decoder", r)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Equal costs on repeated single actions leave the error of mixed archives unbounded.",
            H("Repeated single actions do not bound the error"),
            Blocks(
                Paragraph(Text("There are two states, two actions and two readings, each named 0 and 1, and both states are listed as starts. A step function, costs and a comparison of readings are given as in the module on the uniform error of an archive clock. The word word(a, b) is the archive with the actions a and b in this order, each with reading 0. The statement run(w, x, y, c) says that the archive w is legal from x with the recorded readings, ends at y and has cost c. The statement decoder(r) says that some integer estimate from the archive alone has error at most r on every replay from the two starts.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the refutation applies its proof.")),
                Law("archive-clock-unary-claim", "UnaryAgreementBoundsError", "The claim about repeated single actions", DescribeRole.Definition,
                    Same(claim, All(Vars(step, cost, same), body)),
                    "The first hypothesis says that the comparison of readings decides equality. The second bounds the costs of single steps. The third says that each action repeated twice returns to either state at the same cost 3. The fourth says that the action 0 followed by the action 1 returns to either state, with a cost from the state 0 that is larger by 2 than the cost from the state 1. The claim concludes that some finite r is a uniform error.",
                    "The fourth hypothesis is part of the claim so that its refutation also records the gap of the mixed return. The refutation therefore implies that the claim without this hypothesis is false as well."),
                Law("archive-clock-unary-refutation", "unary_agreement_does_not_bound_error", "The claim is false", DescribeRole.Theorem,
                    Not(claim),
                    "In the witness both actions exchange the two states and return the reading 0. A step costs 2 when the action equals the state, and 1 otherwise. From the state 0 the action 0 followed by the action 1 costs 4, and from the state 1 it costs 2. Each repetition of this word adds 2 to the difference of the two costs, while the two archives stay equal. Hence no r is a uniform error.",
                    "This applies Omega.Computability.archive_unary_agreement_allows_unbounded_mixed_gap, which gives a witness of the four hypotheses for which decoder(r) fails for every r."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Some(Formula variable, Formula body) => Grp(Seq(Open, Exists, Sp, variable, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, DescribeRole role, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), role);
}
