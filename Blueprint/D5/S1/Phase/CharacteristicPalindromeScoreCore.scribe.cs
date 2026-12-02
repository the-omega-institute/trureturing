using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Phase;

internal sealed class CharacteristicPalindromeScoreCoreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "Bounds for a finite cosine score formed from convergent denominators.",
            H("Characteristic Palindrome Score Estimates"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("orbit-position"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.orbitPosition"),
                    H("Unwrapped orbit position"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("n"), Colon, Naturals)),
                        Comma, Named("orbitPosition"), Parenthesized(Seq(Alpha, Comma, F.Id("n"))), Eq,
                        Parenthesized(Seq(F.Id("n"), Plus, D(1))), Alpha))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The index starts with one turn increment of α."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("phase"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.phase"),
                    H("Orbit phase"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("n"), Colon, Naturals)),
                        Comma, Named("phase"), Parenthesized(Seq(Alpha, Comma, F.Id("n"))), Eq, Named("Int"), Dot,
                        Named("fract"), Parenthesized(Seq(Named("orbitPosition"), Parenthesized(Seq(Alpha, Comma,
                        F.Id("n")))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The fractional part takes values in the half-open unit interval."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("turn-cos"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.turnCos"),
                    H("Cosine in turns"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("x"), Colon, Reals)), Comma, Named("turnCos"),
                        Parenthesized(F.Id("x")), Eq, Named("cos"), Parenthesized(Seq(D(2), Pi, Sp, F.Id("x")))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("One unit of the argument corresponds to one full period."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("wave"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.wave"),
                    H("Cosine at a selected frequency"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("q"), Colon, Naturals)), Parenthesized(Seq(F.Id("x"), Colon,
                        Reals)), Comma, Named("wave"), Parenthesized(Seq(F.Id("q"), Comma, F.Id("x"))), Eq,
                        Named("turnCos"), Parenthesized(Seq(F.Id("q"), Sp, F.Id("x")))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The natural frequency multiplies the phase before the cosine."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("score"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.score"),
                    H("Finite endpoint score"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To,
                        Naturals)), Parenthesized(Seq(F.Id("m"), Sp, F.Id("n"), Colon, Naturals)), Comma, Named("score"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("q"), Comma, F.Id("m"), Comma, F.Id("n"))), Eq, Sum,
                        Underscore, Grp(Seq(D(5), Leq, Sp, F.Id("k"), Leq, Sp, F.Id("m"))), Bracketed(Seq(Named("wave"),
                        Parenthesized(Seq(F.Id("q"), Parenthesized(F.Id("k")), Comma, Named("phase"),
                        Parenthesized(Seq(Alpha, Comma, D(0))))), Minus, Named("wave"), Parenthesized(Seq(F.Id("q"),
                        Parenthesized(F.Id("k")), Comma, Named("phase"), Parenthesized(Seq(Alpha, Comma, F.Id("n")))))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The sum is empty for cutoffs below five."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("error"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.error"),
                    H("Convergent error"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)),
                        Parenthesized(Seq(F.Id("k"), Colon, Naturals)), Comma, Named("error"), Parenthesized(Seq(Alpha,
                        Comma, F.Id("p"), Comma, F.Id("q"), Comma, F.Id("k"))), Eq, Lvert, Sp, F.Id("q"),
                        Parenthesized(F.Id("k")), Alpha, Minus, F.Id("p"), Parenthesized(F.Id("k")), Rvert))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The numerator and denominator are read at the same index."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("convergent-bounds"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.ConvergentBounds"),
                    H("Convergent hypotheses"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))), Iff,
                        Bracketed(Seq(F.Id("q"), Parenthesized(D(0)), Eq, D(1), Land, Named("Monotone"),
                        Parenthesized(F.Id("q")), Land, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("k"), Colon,
                        Naturals)), Comma, D(2), F.Id("q"), Parenthesized(F.Id("k")), Leq, Sp, F.Id("q"),
                        Parenthesized(Seq(F.Id("k"), Plus, D(2))))), Land, D(1, 3), Leq, Sp, F.Id("q"), Parenthesized(D(6)),
                        Land, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("k"), Colon, Naturals)), Comma,
                        Named("error"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"), Comma, F.Id("k"))),
                        Leq, D(1), Slash, F.Id("q"), Parenthesized(Seq(F.Id("k"), Plus, D(1))))), Land,
                        Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("k"), Colon, Naturals)), Comma, D(1), Slash,
                        Parenthesized(Seq(F.Id("q"), Parenthesized(F.Id("k")), Plus, F.Id("q"),
                        Parenthesized(Seq(F.Id("k"), Plus, D(1))))), Leq, Named("error"), Parenthesized(Seq(Alpha, Comma,
                        F.Id("p"), Comma, F.Id("q"), Comma, F.Id("k")))))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The structure pairs three growth conditions and a starting value with upper and lower error estimates."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("pos"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.pos"),
                    H("Positive denominators"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("k"), Colon, Naturals)), Comma,
                        D(0), Lt, F.Id("q"), Parenthesized(F.Id("k"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Monotonicity and the zeroth denominator give positivity at every index."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("cutoff-exists"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.cutoff_exists"),
                    H("A convergent cutoff for each positive length"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("L"), Colon, Naturals)), Comma,
                        D(0), Lt, F.Id("L"), Longrightarrow, Exists, Parenthesized(Seq(F.Id("r"), Colon, Naturals)), Comma,
                        F.Id("q"), Parenthesized(F.Id("r")), Leq, Sp, F.Id("L"), Land, Sp, F.Id("L"), Lt, F.Id("q"),
                        Parenthesized(Seq(F.Id("r"), Plus, D(1)))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Two-step doubling produces a denominator above the length. A first crossing supplies the adjacent indices."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("abs-terminal-cos-sum-le"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.abs_terminal_cos_sum_le"),
                    H("Terminal cosine sum"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("x"), Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon,
                        Integers)), Parenthesized(Seq(F.Id("N"), Colon, Naturals)), Comma, Lvert, Sp, F.Id("x"), Minus,
                        F.Id("p"), Rvert, Leq, D(1), Slash, D(2), Longrightarrow, D(2), Leq, Sp, F.Id("N"), Lvert, Sp, F.Id("x"),
                        Minus, F.Id("p"), Rvert, Longrightarrow, Lvert, Sum, Underscore, Grp(Seq(D(0), Leq, Sp, F.Id("t"), Lt,
                        F.Id("N"))), Named("turnCos"), Parenthesized(Seq(Bracketed(Seq(F.Id("t"), Plus, D(2))),
                        F.Id("x"))), Rvert, Leq, Sp, F.Id("N"), Slash, D(4)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The geometric-sum numerator is at most two in modulus. The lower bound on the denominator uses the distance to the specified integer p."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("score-mean-ge"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.score_mean_ge"),
                    H("Mean endpoint score"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("m"), Colon, Naturals)), Comma,
                        D(5), Leq, Sp, F.Id("m"), Longrightarrow, Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash, D(2), Leq,
                        Frac, Grp(Seq(Sum, Underscore, Grp(Seq(D(0), Leq, Sp, F.Id("t"), Lt, D(4), F.Id("q"),
                        Parenthesized(Seq(F.Id("m"), Plus, D(1))))), Named("score"), Parenthesized(Seq(Alpha, Comma,
                        F.Id("q"), Comma, F.Id("m"), Comma, F.Id("t"), Plus, D(1))))), Grp(Seq(D(4), F.Id("q"),
                        Parenthesized(Seq(F.Id("m"), Plus, D(1)))))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Average over the positive endpoints through four times the next denominator."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("score-zero"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.score_zero"),
                    H("Initial endpoint score"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To,
                        Naturals)), Parenthesized(Seq(F.Id("m"), Colon, Naturals)), Comma, Named("score"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("q"), Comma, F.Id("m"), Comma, D(0))), Eq, D(0)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Each summand subtracts the same wave value at the initial endpoint."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("score-edge-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.score_edge_le"),
                    H("Score difference along one interval"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("i"), Sp, F.Id("j"), Sp, F.Id("r"), Sp,
                        F.Id("m"), Colon, Naturals)), Comma, F.Id("i"), Lt, F.Id("j"), Longrightarrow, Sp, F.Id("j"), Minus,
                        F.Id("i"), Lt, F.Id("q"), Parenthesized(Seq(F.Id("r"), Plus, D(1))), Longrightarrow, Lvert,
                        Named("phase"), Parenthesized(Seq(Alpha, Comma, F.Id("i"))), Minus, Parenthesized(Seq(D(1), Minus,
                        Named("phase"), Parenthesized(Seq(Alpha, Comma, F.Id("j"))))), Rvert, Leq, D(3), Slash, F.Id("q"),
                        Parenthesized(F.Id("r")), Longrightarrow, Lvert, Named("score"), Parenthesized(Seq(Alpha, Comma,
                        F.Id("q"), Comma, F.Id("m"), Comma, F.Id("j"))), Minus, Named("score"), Parenthesized(Seq(Alpha,
                        Comma, F.Id("q"), Comma, F.Id("m"), Comma, F.Id("i"))), Rvert, Leq, D(3, 2), Pi))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "At and below the cutoff, cosine symmetry and the comparison phase bound control the score difference. Above the cutoff, the convergent error bounds its change along the orbit. Two-step denominator growth makes both sums geometric and gives the 32π bound."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("finite-score-witness"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScoreCore.exists_score_witness"),
                    H("A large score at a finite endpoint"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("m"), Colon, Naturals)), Comma,
                        D(5), Leq, Sp, F.Id("m"), Longrightarrow, Exists, Parenthesized(Seq(F.Id("n"), Colon, Naturals)),
                        Comma, D(1), Leq, Sp, F.Id("n"), Land, Sp, F.Id("n"), Leq, D(4), F.Id("q"), Parenthesized(Seq(F.Id("m"),
                        Plus, D(1))), Land, Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash, D(2), Leq, Named("score"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("q"), Comma, F.Id("m"), Comma, F.Id("n")))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "For each denominator contributing to the score, the first phase contributes at least three quarters and the terminal phases contribute at most one quarter on average. The latter estimate sums a geometric progression of rotations. Some endpoint among the first four times the (m + 1)-st denominator attains the resulting lower bound."))),
                    DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bracketed(Formula value) => Seq(OpenBracket, value, CloseBracket);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
}
