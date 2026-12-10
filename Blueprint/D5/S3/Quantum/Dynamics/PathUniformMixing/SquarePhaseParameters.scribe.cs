using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class SquarePhaseParametersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The root word and probability parameters for the finite phase law at odd squares.",
        H("Parameters for the odd-square phase law"),
        Blocks(
            Definition("spaced-root-word", "spacedRootWord", "Evenly spaced root word",
                Seq(V("w"), Open, V("j"), Close, Sp, Eq, Sp,
                    new Formula.Power(Zeta, Seq(D(2), V("j")))),
                "Let p and b be natural numbers with p ≥ 5 and p = 2b + 1. Assume ζ is a primitive p-th root with nonnegative real part. The word is indexed by 0 ≤ j < b. Its entries have p-th power one. If S is their sum, the geometric sum gives ζ(ζ + 1)S = −1. Since |ζ| = 1 and |ζ + 1| ≥ 1, the sum has norm at most one."),
            Definition("square-mixing-weights", "squareMixingWeights", "Grouped and correlated probabilities",
                Seq(V("x"), Sp, Eq, Sp, new Formula.Fraction(
                        Difference(D(1), new Formula.Fraction(LambdaLower, Seq(V("p"), Sp, Plus, Sp, D(1)))),
                        V("p")),
                    Comma, Sp, Alpha, Sp, Eq, Sp,
                    new Formula.Fraction(Seq(LambdaLower, Sp, V("p"), Open, Difference(V("p"), D(2)), Close),
                        Seq(Open, Difference(V("p"), D(1)), Close, Open,
                            Difference(Seq(V("p"), Sp, Plus, Sp, D(1)), LambdaLower), Close))),
                "For real p ≥ 3 put λ = 1 + 1/(2p). Then λ > 1, both x and α lie strictly between zero and one, and x − (1 − x)/(p − 1) and −xα/(p − 2) both equal −λ/(p² − 1)."),
            Definition("opposite-word-weight", "oppositeWordWeight", "All-one word probability",
                Seq(V("t"), Sp, Eq, Sp, new Formula.Fraction(
                    Difference(new Formula.Fraction(new Formula.Power(V("b"), D(2)),
                        Difference(Seq(D(2), V("b")), D(1))), V("u")),
                    Difference(new Formula.Power(V("b"), D(2)), V("u")))),
                "Let b > 1 and u ≤ 1 be real. The probability t lies in [0, 1]. Weighting the squared sums b² and u by t and 1 − t gives b²/(2b − 1). The weighted average of (v − b)/(b(b − 1)) over these values of v is −1/(2b − 1), as is the weighted average of −v/b²."))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))), DescribeRole.Definition);

    private static Formula V(string name) => F.Id(name);

    private static Formula Difference(Formula first, Formula second) => Seq(first, Sp, Minus, Sp, second);
}
