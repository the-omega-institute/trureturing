using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit.Admissibility;

internal sealed class WuLouPalindromicPINNLengthsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact lengths of palindromic decimal PINNs, including those with distinct digits.",
        H("Lengths of Palindromic PINNs"),
        Blocks(
            Paragraph(Text(
                "Question 6 under Open Problems and Future Research in §9 (p. 13) of the "
                + "cited journal article asks, \"What about palindromic PINNs?\" "
                + "The theorem answers that clause by classifying the lengths of all palindromic "
                + "PINNs and of those with at least two distinct digits.")),
            Describe.Lean(
                DescribeId.Create("wu-lou-palindromic-pinn-lengths"),
                DeclarationHandle.Create(
                    "D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths"),
                H("Exact length classification"),
                StatementSource.FromAuthor(LengthClassificationFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Digit/wu2025pinn")),
                Blocks(
                    Paragraph(Text(
                        "A DecimalPINN has a nonempty decimal digit list with a nonzero "
                        + "most significant digit. Its digit sum divides the base-ten value "
                        + "of every permutation, including those with leading zeros. "
                        + "A palindrome reads the same in either direction. "
                        + "The mixed case requires two distinct digit values and allows zeros.")),
                    Paragraph(Text(
                        "The journal already supplies the digit multisets for all odd lengths. "
                        + "Section 4.1 includes 1, Section 5.2 lists 117 whose permutations "
                        + "include 171, and Section 6.3 and Theorem 1 supply the three-ones "
                        + "multisets for the larger odd lengths. At length zero there is no "
                        + "witness. At length one there is a palindrome but no mixed one. "
                        + "At length three use 171, of digit sum nine. At each odd length "
                        + "from five onward, put a 1 at each end and at the center, with zeros "
                        + "in the two equal nonempty runs. The sum is three. "
                        + "In each construction the sum divides nine, so it divides every "
                        + "permuted value by the decimal digit-sum congruence.")),
                    Paragraph(Text(
                        "The necessity proof excludes every positive even length. Divide the "
                        + "digits by their positive greatest common divisor. The digit sum and "
                        + "each permuted value scale by the same factor, so the normalized "
                        + "number is still a PINN of the same length and is still a palindrome. "
                        + "At even length the mirrored pairs make its sum even. Putting each "
                        + "digit in the units position forces every normalized digit to be "
                        + "even, contradicting their greatest common divisor of one."))),
                DescribeRole.Theorem))));

    private static Formula LengthClassificationFormula()
    {
        var k = F.Id("k");
        var digits = Call("digits", F.Id("d"));
        var hasLength = new Formula.Relation(Call("length", digits), FormulaRelationOperator.Equal, k);
        var isPalindrome = Call("Palindrome", digits);
        var distinct = Bind(FormulaQuantifier.Exists, "a", digits,
            Bind(FormulaQuantifier.Exists, "b", digits,
                new Formula.Relation(F.Id("a"), FormulaRelationOperator.NotEqual, F.Id("b"))));
        var palindrome = Bind(FormulaQuantifier.Exists, "d", F.Id("DecimalPINN"),
            And(hasLength, isPalindrome));
        var mixedPalindrome = Bind(FormulaQuantifier.Exists, "d", F.Id("DecimalPINN"),
            And(hasLength, And(isPalindrome, Parens(distinct))));
        var odd = Call("Odd", k);
        var oddAndAtLeastThree = And(odd,
            new Formula.Relation(F.D(3), FormulaRelationOperator.LessThanOrEqual, k));

        var classification = And(
            Parens(Iff(Parens(palindrome), odd)),
            Parens(Iff(Parens(mixedPalindrome), Parens(oddAndAtLeastThree))));
        return F.Disp(Bind(FormulaQuantifier.ForAll, "k", F.Seq(F.Mathbb, F.Grp(F.Id("N"))),
            Parens(classification)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), domain, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Parens(Formula value) => F.Seq(F.Open, value, F.Close);
}
