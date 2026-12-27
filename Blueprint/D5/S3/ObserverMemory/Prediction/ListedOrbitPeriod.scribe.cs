using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Prediction;

internal sealed class ListedOrbitPeriodDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Prediction/ListedOrbitPeriod";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        Formula e = F.Id("e");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula step = F.Id("F");
        Formula later = C("orbit", step, x, Plus(t, p));
        Formula now = C("orbit", step, x, t);
        return DocumentDefinition.Create(ScribeNode.Create(
            "An orbit within n listed states has entry time plus period at most n, as do readouts.",
            H("Period of an orbit within a list of states"),
            Blocks(
                Paragraph(Text("A function F acts on the states of a type S, and orbit(F, x, t) is the state after t steps from x. The states need no equality test. A finite list s of states with length(s) entries is given, possibly with repetitions.")),
                Paragraph(Text("The module on the period bound for finite types states the same bounds for a finite type of states. The mathematics belongs to OmegaMath, and the theorem below applies its proofs.")),
                Law("listed-orbit-period", "orbit_and_readout_period", "Entry time and period of an orbit and its readouts",
                    All(Vars(step, q, x, s), If(All(t, If(Le(t, C("length", s)), C("mem", now, s))),
                        Some(Vars(e, p), And(Lt(D(0), p), Le(Plus(e, p), C("length", s)), All(t, If(Le(e, t), And(Eq(later, now), Eq(C("q", later), C("q", now))))))))),
                    "The letter e, written μ in the Lean source, is a step from which on the orbit is periodic, and p is a period. The readout q is an arbitrary function on the states. Only the first length(s) + 1 states of the orbit are assumed to be in the list; the conclusion covers all steps.",
                    "This is Omega.FiniteOrbit.exists_period."))));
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
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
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
