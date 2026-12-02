using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Phase;

internal sealed class CharacteristicPalindromeScoreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "Rotation-cell reflection and finite palindromic-length witnesses for characteristic prefixes.",
            H("Characteristic Palindrome Witnesses"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("reflected-distance"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.ReflectedDistance"),
                    H("Distance after reflection"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To,
                        Naturals)), Comma, Named("ReflectedDistance"), Parenthesized(Seq(Alpha, Comma, F.Id("q"))), Iff,
                        Bracketed(Seq(Forall, Parenthesized(Seq(F.Id("i"), Sp, F.Id("j"), Sp, F.Id("r"), Colon, Naturals)), Comma,
                        F.Id("i"), Lt, F.Id("j"), Longrightarrow, Named("Palindrome"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("j"), Minus, F.Id("i"), Comma, F.Id("i"))))), Longrightarrow, Sp, F.Id("q"),
                        Parenthesized(F.Id("r")), Leq, Sp, F.Id("j"), Minus, F.Id("i"), Longrightarrow, Sp, F.Id("j"), Minus,
                        F.Id("i"), Lt, F.Id("q"), Parenthesized(Seq(F.Id("r"), Plus, D(1))), Longrightarrow, D(3), Lt,
                        F.Id("q"), Parenthesized(F.Id("r")), Longrightarrow, Lvert, Named("phase"), Parenthesized(Seq(Alpha,
                        Comma, F.Id("i"))), Minus, Parenthesized(Seq(D(1), Minus, Named("phase"), Parenthesized(Seq(Alpha,
                        Comma, F.Id("j"))))), Rvert, Leq, D(3), Slash, F.Id("q"), Parenthesized(F.Id("r"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The comparison concerns palindrome endpoints at the adjacent-denominator cutoff when the smaller denominator exceeds three."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("pinned-reflected-distance"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.pinned_reflected_distance"),
                    H("Reflected distance at the computed convergents"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Comma, Named("Irrational"), Parenthesized(Alpha),
                        Longrightarrow, D(0), Lt, Alpha, Longrightarrow, Alpha, Lt, D(1), Longrightarrow,
                        Named("ReflectedDistance"), Parenthesized(Seq(Alpha, Comma, Named("convergentDenominator"),
                        Parenthesized(Alpha)))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The common open cell has width at most three divided by the cutoff denominator."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("palindrome-score-edge-le"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.palindrome_score_edge_le"),
                    H("Score change across a palindrome"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Named("ReflectedDistance"), Parenthesized(Seq(Alpha, Comma, F.Id("q"))),
                        Longrightarrow, Forall, Parenthesized(Seq(F.Id("m"), Sp, F.Id("i"), Sp, F.Id("j"), Colon, Naturals)),
                        Comma, F.Id("i"), Lt, F.Id("j"), Longrightarrow, Named("Palindrome"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("j"), Minus, F.Id("i"), Comma, F.Id("i"))))), Longrightarrow, Lvert, Named("score"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("q"), Comma, F.Id("m"), Comma, F.Id("j"))), Minus,
                        Named("score"), Parenthesized(Seq(Alpha, Comma, F.Id("q"), Comma, F.Id("m"), Comma, F.Id("i"))),
                        Rvert, Leq, D(3, 2), Pi))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The length chooses a convergent cutoff. Small denominators use the unit-interval bound and larger ones use reflected distance."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("characteristic-finite-witness"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.characteristic_finite_witness"),
                    H("Finite characteristic-prefix witness"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("p"), Colon, Naturals, To,
                        Integers)), Parenthesized(Seq(F.Id("q"), Colon, Naturals, To, Naturals)), Comma,
                        Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma, F.Id("p"), Comma, F.Id("q"))),
                        Longrightarrow, Named("ReflectedDistance"), Parenthesized(Seq(Alpha, Comma, F.Id("q"))),
                        Longrightarrow, Forall, Parenthesized(Seq(F.Id("m"), Colon, Naturals)), Comma, D(5), Leq, Sp,
                        F.Id("m"), Longrightarrow, Exists, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma, D(1),
                        Leq, Sp, F.Id("n"), Land, Sp, F.Id("n"), Leq, D(4), F.Id("q"), Parenthesized(Seq(F.Id("m"), Plus, D(1))),
                        Land, Named("ceil"), Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash,
                        Parenthesized(Seq(D(6, 4), Pi))))), Leq, Named("PL"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("n"), Comma, D(0)))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Telescoping the score along a minimal factorization turns the endpoint score into a lower bound for palindromic length."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("witness-length-lower-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.witness_length_lower_bound"),
                    H("From palindromic length to length"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("m"), Sp, F.Id("n"), Colon,
                        Naturals)), Comma, Named("ceil"), Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))),
                        Slash, Parenthesized(Seq(D(6, 4), Pi))))), Leq, Named("PL"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("n"), Comma, D(0))))), Longrightarrow, Named("ceil"),
                        Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash, Parenthesized(Seq(D(6, 4),
                        Pi))))), Leq, Sp, F.Id("n")))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Single letters give an upper bound for palindromic length by the length of the prefix."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("witness-lengths-eventually-ge"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.witness_lengths_eventually_ge"),
                    H("A cutoff for any length threshold"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("B"), Colon, Naturals)), Comma, Exists, Parenthesized(Seq(F.Id("M"),
                        Colon, Naturals)), Comma, Forall, Parenthesized(Seq(F.Id("m"), Sp, F.Id("n"), Colon, Naturals)), Comma,
                        F.Id("M"), Leq, Sp, F.Id("m"), Longrightarrow, Named("ceil"),
                        Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash, Parenthesized(Seq(D(6, 4),
                        Pi))))), Leq, Sp, F.Id("n"), Longrightarrow, Sp, F.Id("B"), Leq, Sp, F.Id("n")))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Choose the cutoff greater than four plus the threshold multiplied by 64π."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("reflected-palindrome-cell"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.reflected_palindrome_cell"),
                    H("Reflection in a characteristic palindrome"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Bracketed(Seq(Named("Fact"),
                        Parenthesized(Seq(Named("Irrational"), Parenthesized(Alpha))))), Parenthesized(Seq(F.Id("i"), Sp,
                        F.Id("j"), Colon, Naturals)), Comma, D(0), Lt, Alpha, Longrightarrow, Alpha, Lt, D(1),
                        Longrightarrow, Sp, F.Id("i"), Lt, F.Id("j"), Longrightarrow, Named("Palindrome"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("j"), Minus, F.Id("i"), Comma, F.Id("i"))))), Longrightarrow, Exists,
                        Parenthesized(Seq(F.Id("r"), Colon, Named("Fin"), Parenthesized(Seq(F.Id("j"), Minus, F.Id("i"),
                        Plus, D(1))))), Comma, Named("phase"), Parenthesized(Seq(Alpha, Comma, F.Id("i"))), InMacro,
                        Named("Ioo"), Parenthesized(Seq(Named("rotationCut"), Parenthesized(Seq(Alpha, Comma, F.Id("j"),
                        Minus, F.Id("i"), Plus, D(1), Comma, Named("r"), Dot, Named("castSucc"))), Comma,
                        Named("rotationCut"), Parenthesized(Seq(Alpha, Comma, F.Id("j"), Minus, F.Id("i"), Plus, D(1),
                        Comma, Named("r"), Dot, Named("succ"))))), Land, D(1), Minus, Named("phase"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("j"))), InMacro, Named("Ioo"),
                        Parenthesized(Seq(Named("rotationCut"), Parenthesized(Seq(Alpha, Comma, F.Id("j"), Minus,
                        F.Id("i"), Plus, D(1), Comma, Named("r"), Dot, Named("castSucc"))), Comma, Named("rotationCut"),
                        Parenthesized(Seq(Alpha, Comma, F.Id("j"), Minus, F.Id("i"), Plus, D(1), Comma, Named("r"), Dot,
                        Named("succ")))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "A characteristic palindrome on the half-open index interval [i,j) has the same successive floor increments as the readout from the reflected terminal phase. The two characteristic phases avoid all relevant cuts by irrationality and positivity of the orbit indices. The common floor profile puts both phases in the same open rotation cell."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("pinned-characteristic-witness"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_finite_witness"),
                    H("Finite witness at the computed convergents"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("m"), Colon, Naturals)),
                        Comma, Named("Irrational"), Parenthesized(Alpha), Longrightarrow, D(0), Lt, Alpha, Longrightarrow,
                        Alpha, Lt, D(1), Longrightarrow, D(5), Leq, Sp, F.Id("m"), Longrightarrow, Exists,
                        Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma, D(1), Leq, Sp, F.Id("n"), Land, Sp, F.Id("n"), Leq,
                        D(4), Named("convergentDenominator"), Parenthesized(Seq(Alpha, Comma, F.Id("m"), Plus, D(1))),
                        Land, Named("ceil"), Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash,
                        Parenthesized(Seq(D(6, 4), Pi))))), Leq, Named("PL"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("n"), Comma, D(0)))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "The convergent grid bounds the rotation-cell width by three divided by the cutoff denominator. Each palindrome piece changes the score by at most 32π. Telescoping along a minimum palindrome factorization and applying the finite score witness gives the stated ceiling lower bound."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("characteristic-witness-lengths-eventually-large"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_witnesses_eventually_ge"),
                    H("Witness lengths exceed any fixed threshold"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Colon, Naturals)),
                        Comma, Named("Irrational"), Parenthesized(Alpha), Longrightarrow, D(0), Lt, Alpha, Longrightarrow,
                        Alpha, Lt, D(1), Longrightarrow, Exists, Parenthesized(Seq(F.Id("M"), Colon, Naturals)), Comma,
                        Forall, Parenthesized(Seq(F.Id("m"), Colon, Naturals)), Comma, F.Id("M"), Leq, Sp, F.Id("m"),
                        Longrightarrow, Exists, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma, D(1), Leq, Sp,
                        F.Id("n"), Land, Sp, F.Id("B"), Leq, Sp, F.Id("n"), Land, Sp, F.Id("n"), Leq, D(4),
                        Named("convergentDenominator"), Parenthesized(Seq(Alpha, Comma, F.Id("m"), Plus, D(1))), Land,
                        Named("ceil"), Grp(Bracketed(Seq(Parenthesized(Seq(F.Id("m"), Minus, D(4))), Slash,
                        Parenthesized(Seq(D(6, 4), Pi))))), Leq, Named("PL"),
                        Parenthesized(Seq(Named("lowerMechanicalFactor"), Parenthesized(Seq(Alpha, Comma, Alpha, Comma,
                        F.Id("n"), Comma, D(0)))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "The factorization into single letters bounds palindromic length by word length. The ceiling lower bound for the witness cost therefore also bounds its length, and this bound grows with the cutoff."))),
                    DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bracketed(Formula value) => Seq(OpenBracket, value, CloseBracket);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
}
