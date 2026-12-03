using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability.ExtremeValueCopula;

internal sealed class ExponentialRaceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace";

    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Natural => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, F.Id(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula SumOver(string name, Formula type, Formula value) =>
        Seq(Sum, Underscore, Grp(F.Id(name), InMacro, Sp, type), Sp, value);
    private static Formula Weights(Formula count, Formula body) =>
        All("n", Natural, All("a", Seq(Call("Fin", count), To, Sp, Real),
        All("b", Seq(Call("Fin", count), To, Sp, Real), body)));
    private static Formula Count => Seq(F.Id("n"), Plus, D(1));
    private static Formula PositiveWeights => Seq(
        Open, All("i", Call("Fin", Count), Seq(D(0), Lt, Call("a", F.Id("i")), Land, Sp,
            D(0), Lt, Call("b", F.Id("i")))), Close, Implies, Sp);
    private static Formula Threshold => Call("max",
        Seq(Call("a", F.Id("i")), F.Id("x")), Seq(Call("b", F.Id("i")), F.Id("y")));
    private static Formula Winner => Call("commonWinner", F.Id("a"), F.Id("b"), F.Id("i"));
    private static Formula Successor => Call("succAbove", F.Id("i"), F.Id("j"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive exponential races give joint tails and exact signed concordance.", H("Exponential races"), Blocks(
            Describe.Lean(DescribeId.Create("clocklaw-joint-tail"),
                DeclarationHandle.Create(Module + ".clockLaw_joint_tail"),
                H("Joint exponential-clock tails"), StatementSource.FromAuthor(Disp(Weights(F.Id("n"), All("x", Real, All("y", Real, Seq(
                    Open, All("i", Call("Fin", F.Id("n")), Seq(D(0), Leq, Sp, Threshold)),
                    Close, Implies, Sp,
                    Call("clockLaw", F.Id("n"), Seq(OpenBrace, F.Id("e"), Mid, Sp,
                        All("i", Call("Fin", F.Id("n")), Seq(
                            Seq(Call("a", F.Id("i")), F.Id("x")), Leq, Sp, Call("e", F.Id("i")),
                            Land, Sp, Seq(Call("b", F.Id("i")), F.Id("y")), Leq, Sp, Call("e", F.Id("i")))),
                        CloseBrace)),
                    Eq, Call("ofReal", Call("exp", Seq(Minus, SumOver("i", Call("Fin", F.Id("n")), Threshold)))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Independence turns the simultaneous threshold event into a product of exponential tails."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("kendallclock-eq-sum"),
                DeclarationHandle.Create(Module + ".kendallClock_eq_sum"),
                H("Kendall concordance from common winners"), StatementSource.FromAuthor(Disp(Weights(Count, Seq(PositiveWeights,
                    Call("kendallClock", F.Id("a"), F.Id("b")), Eq,
                    SumOver("i", Call("Fin", Count),
                        Call("toReal", Call("clockLaw", Count, Winner))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pooling two clocks per index produces independent fair copy labels. The labels at the two minimizing indices agree automatically for a common winner and with probability one half otherwise."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("commonwinner-formula"),
                DeclarationHandle.Create(Module + ".commonWinner_formula"),
                H("Probability of a common winning clock"), StatementSource.FromAuthor(Disp(Weights(Count, Seq(PositiveWeights, All("i", Call("Fin", Count),
                    Seq(Call("clockLaw", Count, Winner), Eq, Call("ofReal", Seq(Frac, Grp(D(1)),
                        Grp(D(1), Plus, SumOver("j", Call("Fin", F.Id("n")),
                            Call("max",
                                Seq(Frac, Grp(Call("a", Successor)), Grp(Call("a", F.Id("i")))),
                                Seq(Frac, Grp(Call("b", Successor)), Grp(Call("b", F.Id("i"))))))))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Condition on the candidate clock and integrate the simultaneous thresholds for the other clocks."))), DescribeRole.Theorem))));
}
