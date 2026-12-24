using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class VincularStackCatalanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sorting class of the stack avoiding 1-23 and 2-13 has Catalan cardinality.",
        H("Catalan Enumeration for the 1-23 and 2-13 Stack"),
        Blocks(Describe.Lean(
            DescribeId.Create("vincular-stack-catalan-enumeration"),
            DeclarationHandle.Create("D5/S3/Combinatorics/VincularStack/VincularStackCatalan.result"),
            H("Catalan cardinality"),
            StatementSource.FromAuthor(Disp(CountingFormula())),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Words/zhao2024vincular")),
            Blocks(
                Paragraph(Text("For every natural n, the count is the number of permutations of "
                    + "one through n whose output under the right-greedy stack avoiding 1-23 and "
                    + "2-13 avoids classical 231. The final two entries of each stack pattern "
                    + "are adjacent. The length-zero class contains the empty permutation.")),
                Paragraph(Text("Zhao poses the positive-size enumeration in Table 4. "
                    + "Baril, Cerbai, Khalil and Vajnovszki prove the classical pair's "
                    + "reversal bijection and Catalan count in Lemma 2 and Theorem 2. "
                    + "Berlow gives the general classical reversal criterion in Theorem 1.5. "
                    + "The Lean proof below reverses the adjacent-pair machine directly.")),
                Paragraph(Text("Read the stack from the top down. A push is blocked when some "
                    + "adjacent pair of existing entries has its second value larger than both "
                    + "its first value and the incoming value, with all three values distinct. "
                    + "When the latest pop makes a push legal, swapping the incoming entry "
                    + "and the last popped entry gives the blocker for the reverse move. "
                    + "Reversing the moves makes the first stack a permutation bijection.")),
                Paragraph(Text("A 231-avoiding permutation splits at its largest entry into "
                    + "a left and a right avoider, with every left value smaller than every "
                    + "right value. The two intervals are fixed by the split position. The "
                    + "product of their counts, summed over positions of the maximum, yields "
                    + "the Catalan recurrence."))),
            DescribeRole.Theorem))));

    private static Formula CountingFormula()
    {
        var n = StrataLint.Scribe.FormulaDsl.Id("n");
        var count = new Formula.FunctionCall(FormulaIdentifier.Create("sortableCount"), [n]);
        var catalan = new Formula.FunctionCall(FormulaIdentifier.Create("catalan"), [n]);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"),
            StrataLint.Scribe.FormulaDsl.Id("Nat"), new Formula.Relation(count, FormulaRelationOperator.Equal, catalan));
    }
}
