using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability.ExtremeValueCopula;

internal sealed class CopulaLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw";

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
    private static Formula IntervalPair(string kind) => Seq(
        F.Id("u"), InMacro, Sp, Call(kind, D(0), D(1)), Land, Sp,
        F.Id("v"), InMacro, Sp, Call(kind, D(0), D(1)));
    private static Formula Cdf(Formula u, Formula v) => Call("copulaCDF", F.Id("a"), F.Id("b"), u, v);
    private static Formula Power(Formula value) => Seq(value, Caret, Grp(F.Id("r")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponentiated exponential races give max-stable copula laws and their Kendall readout.", H("The copula law of an exponential race"), Blocks(
            Describe.Lean(DescribeId.Create("cdf-log-formula"),
                DeclarationHandle.Create(Module + ".cdf_log_formula"),
                H("CDF on the positive square"), StatementSource.FromAuthor(Disp(Weights(Count, Seq(PositiveWeights, All("u", Real, All("v", Real, Seq(
                    Open, IntervalPair("Ioc"), Close, Implies, Sp, Cdf(F.Id("u"), F.Id("v")), Eq,
                    Call("exp", Seq(Minus, SumOver("i", Call("Fin", Count), Call("max",
                        Seq(Call("a", F.Id("i")), Open, Minus, Call("log", F.Id("u")), Close),
                        Seq(Call("b", F.Id("i")), Open, Minus, Call("log", F.Id("v")), Close)))))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pushforward law sends each scaled minimum to the exponential of its negation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("max-stable"),
                DeclarationHandle.Create(Module + ".max_stable"),
                H("Max stability on the closed square"), StatementSource.FromAuthor(Disp(Weights(Count, Seq(PositiveWeights, All("u", Real, All("v", Real, All("r", Real, Seq(
                    Open, IntervalPair("Icc"), Land, Sp, D(0), Lt, F.Id("r"), Close, Implies, Sp,
                    Cdf(Power(F.Id("u")), Power(F.Id("v"))), Eq,
                    Power(Seq(Open, Cdf(F.Id("u"), F.Id("v")), Close)))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exponent in the CDF scales linearly under the power transformation. The zero-coordinate faces are covered by the vanishing CDF."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("kendalltau-eq-clock"),
                DeclarationHandle.Create(Module + ".kendallTau_eq_clock"),
                H("Kendall concordance for the pushforward law"), StatementSource.FromAuthor(Disp(Weights(Count, Seq(PositiveWeights,
                    Call("kendallTau", Call("copulaLaw", F.Id("a"), F.Id("b"))), Eq,
                    Call("kendallClock", F.Id("a"), F.Id("b")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Strict concordance is transported along the coordinate map. Ties between independent draws have probability zero."))), DescribeRole.Theorem))));
}
