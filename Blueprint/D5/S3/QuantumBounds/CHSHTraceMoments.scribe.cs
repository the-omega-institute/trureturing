using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class CHSHTraceMomentsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/CHSHTraceMoments.";

    private static Formula Trace(params Formula[] argument) => F.Seq(
        F.Operatorname, F.Grp(F.Id("Tr")), F.Open, F.Seq(argument), F.Close);

    private static Formula OddPower() => F.Seq(
        F.Id("S"), F.Caret, F.Grp(F.D(2), F.Id("r"), F.Plus, F.D(1)));

    private static Formula SquareOne(string setting, byte index) => F.Seq(
        F.Id(setting), F.Underscore, F.Grp(F.D(index)), F.Caret, F.Grp(F.D(2)), F.Eq, F.Id("I"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclicity of the ordinary matrix trace cancels positive commutator powers in odd " +
        "CHSH moments and reduces every odd trace moment to the trace of the CHSH matrix.",
        H("Odd CHSH Trace Moments"),
        Blocks(
            Paragraph(Text("Let S be the four-term CHSH matrix on the product of two finite " +
                "complex index spaces. Write K and L for Alice's and Bob's setting commutators. " +
                "The area term C is minus their Kronecker product. All traces are ordinary " +
                "complex matrix traces. The exponents r and k are natural numbers. Either index space may be empty.")),
            Describe.Lean(
                DescribeId.Create("odd-mixed-chsh-trace-vanishes"),
                DeclarationHandle.Create(Owner + "trace_odd_pow_mul_area_pow"),
                H("Mixed odd CHSH traces vanish"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    SquareOne("A", 0), F.Sp, F.Land, F.Sp, SquareOne("A", 1), F.Quad,
                    F.Rightarrow, F.Quad, Trace(OddPower(), F.Id("C"), F.Caret, F.Grp(F.Id("k"), F.Plus, F.D(1))),
                    F.Eq, F.D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume Alice's two matrices square to the identity. " +
                    "Bob's matrices are arbitrary. For natural r and k, let R be the odd CHSH power " +
                    "and let P and Q be K and L acting on their own tensor factors. P anticommutes " +
                    "with S and therefore with R. P and Q commute, their product is minus C, and " +
                    "P commutes with C. For T equal to R Q C to the kth power, the two products P T " +
                    "and T P are opposites. Their traces agree by cyclicity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-chsh-trace-reduction"),
                DeclarationHandle.Create(Owner + "trace_odd_pow"),
                H("Every odd CHSH trace is determined by the first trace"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    SquareOne("A", 0), F.Sp, F.Land, F.Sp, SquareOne("A", 1), F.Sp, F.Land, F.Sp,
                    SquareOne("B", 0), F.Sp, F.Land, F.Sp, SquareOne("B", 1), F.Quad,
                    F.Rightarrow, F.Quad, Trace(OddPower()), F.Eq, F.D(4), F.Caret, F.Grp(F.Id("r")),
                    F.Thin, Trace(F.Id("S"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Now assume all four matrices square to the identity. " +
                    "For each natural r, substitute the Landau square identity into the next odd " +
                    "power. The mixed trace with one copy of C vanishes, so the next odd trace " +
                    "is four times the previous one. The recurrence starts at the trace of S."))),
                DescribeRole.Theorem))));
}
