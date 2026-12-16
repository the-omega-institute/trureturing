using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit.Admissibility;

internal sealed class WuLouMixedZeroFreePINNLengthsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The lengths of mixed zero-free decimal PINNs from ten digits onward.",
        H("Lengths of Mixed Zero-Free PINNs"),
        Blocks(
            Paragraph(Text(
                "In Section 9, Open Problems and Future Research, Question 4 (p. 13) of "
                + "Huiling Wu and Senyue Lou's Permutation-Invariant Niven Numbers "
                + "(Symmetry 18(1), 186, 2026), the authors ask, "
                + "\"Can we find PINNs without zeros for k ≥ 10?\" "
                + "The end of Section 6.3 (p. 9) sets aside repdigit PINNs when reporting "
                + "that no zero-free examples of these lengths had been found. "
                + "The theorem classifies the lengths in this non-repdigit case. "
                + "They are 12, 15, 18, 21, 24, and 42.")),
            Describe.Lean(
                DescribeId.Create("wu-lou-mixed-zero-free-pinn-lengths-result"),
                DeclarationHandle.Create("D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result"),
                H("Exact length spectrum"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Digit/wu2025pinn")),
                Blocks(
                    Paragraph(Text(
                        "A DecimalPINN has a decimal digit list whose sum divides the "
                        + "value of every permutation. Here all digits are positive and "
                        + "at least two digit values occur.")),
                    Paragraph(Text(
                        "For necessity, divide the digits by their greatest common divisor. "
                        + "The swap divisibility and coprimality with ten restrict the normalized "
                        + "digit sum to 21, 27, or 63. For sum 27 the length is a multiple "
                        + "of three strictly below 27. For sums 21 and 63 the length is "
                        + "a multiple of 42 and at most the digit sum.")),
                    Paragraph(Text(
                        "For sufficiency, digits 1 and 4 with sum 27 give the first five lengths. "
                        + "Thirty-nine copies of 1 and three copies of 8 give length 42. "
                        + "The divisibility checks apply to every permutation of each witness."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wu-lou-mixed-zero-free-pinn-lengths"),
                    ResolutionKind.Proved)))));

    private static Formula ResultFormula()
    {
        var k = F.Id("k");
        var digits = new Formula.Apply(F.Id("digits"), [F.Id("d")]);
        var length = new Formula.Apply(F.Id("length"), [digits]);
        var zeroFree = Bind(FormulaQuantifier.ForAll, "a", digits, F.Seq(F.D(0), F.Lt, F.Id("a")));
        var mixed = Bind(FormulaQuantifier.Exists, "a", digits,
            Bind(FormulaQuantifier.Exists, "b", digits, F.Seq(F.Id("a"), F.Neq, F.Sp, F.Id("b"))));
        var witness = Bind(FormulaQuantifier.Exists, "d", F.Id("DecimalPINN"),
            F.Seq(length, F.Eq, k, F.Land, F.Sp, Parens(zeroFree), F.Land, F.Sp, Parens(mixed)));
        var lengths = F.Seq(F.OpenBrace, F.D(1, 2), F.Comma, F.D(1, 5), F.Comma,
            F.D(1, 8), F.Comma, F.D(2, 1), F.Comma, F.D(2, 4), F.Comma, F.D(4, 2),
            F.CloseBrace);
        return F.Disp(Bind(FormulaQuantifier.ForAll, "k", F.Seq(F.Mathbb, F.Grp(F.Id("N"))),
            F.Seq(F.D(1, 0), F.Le, F.Sp, k, F.Implies,
                Parens(F.Seq(Parens(witness), F.Iff, F.Sp, k, F.InMacro, F.Sp, lengths)))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), domain, body);

    private static Formula Parens(Formula value) => F.Seq(F.Open, value, F.Close);
}
