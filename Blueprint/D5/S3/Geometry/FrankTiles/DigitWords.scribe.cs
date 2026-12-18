using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class DigitWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/DigitWords";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite digit words, their residues, and the reverse carry absorption estimate.",
        H("Balanced ternary and uniform survival"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ternary-value"),
                DeclarationHandle.Create(Module + ".ternaryValue"),
                H("Least-significant-first evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a length-T integer vector a, the evaluation is the sum of 3^i a_i over 0 ≤ i < T."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("balanced-ternary-unique"),
                DeclarationHandle.Create(Module + ".balanced_ternary_unique"),
                H("Balanced ternary uniqueness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Two vectors of the same length with coordinates in {-1, 0, 1} and equal evaluations coincide. Reduction modulo three fixes the first coordinate, and division by three gives the induction on the tail."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("digit"),
                DeclarationHandle.Create(Module + ".Digit"),
                H("The residue alphabet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Digit is Fin 3, consisting of the three residue codes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("word"),
                DeclarationHandle.Create(Module + ".Word"),
                H("Finite input words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A word of length T is a function from Fin T to Digit."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus"),
                DeclarationHandle.Create(Module + ".modulus"),
                H("Large digit parameter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("M is the integer 3k+1 for natural k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("large-digit"),
                DeclarationHandle.Create(Module + ".largeDigit"),
                H("Large-digit indicator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The large-digit indicator is one at code 1 and zero at the other two codes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("small-digit"),
                DeclarationHandle.Create(Module + ".smallDigit"),
                H("Negative-digit indicator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The small-digit coordinate is minus one at code 2 and zero at the other two codes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("digit-value"),
                DeclarationHandle.Create(Module + ".digitValue"),
                H("The three residue digits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("M = 3k+1. Digit codes 0, 1, 2 have integer values 0, M, -1. The value is M times the large-digit indicator plus the small-digit indicator, which is -1 at code 2 and zero elsewhere."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("digit-value-alphabet"),
                DeclarationHandle.Create(Module + ".digitValue_alphabet"),
                H("Exact alphabet values"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At codes 0, 1 and 2 the integer values are respectively 0, M and -1 for every natural k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("word-value"),
                DeclarationHandle.Create(Module + ".wordValue"),
                H("Reverse word value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A length-T word of residue codes is evaluated least-significant-first, using digitValue in ternaryValue."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("word-value-mod-injective"),
                DeclarationHandle.Create(Module + ".wordValue_mod_injective"),
                H("Distinct finite word residues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every k and length T, the word evaluation modulo 3^T is injective. The three digit values have distinct residues modulo three, so equality of the residue determines the leading low-order digit and recursively the remaining word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("output-digit"),
                DeclarationHandle.Create(Module + ".outputDigit"),
                H("Unique output digit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every integer displacement s and input code d, choose the code of the unique digit e for which s + digitValue(k,d) - digitValue(k,e) is divisible by three."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("step"),
                DeclarationHandle.Create(Module + ".step"),
                H("Reverse displacement update"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The next signed displacement is the integer (s + digitValue(k,d) - digitValue(k,e))/3 with e the selected output code."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("output-digit-eq-iff"),
                DeclarationHandle.Create(Module + ".outputDigit_eq_iff"),
                H("Residue matching"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("An output code e is selected exactly when the signed numerator is divisible by three."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("step-spec"),
                DeclarationHandle.Create(Module + ".step_spec"),
                H("Exact carry equation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Three times the next displacement equals the initial one plus the input digit value minus the selected output value."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("step-zero"),
                DeclarationHandle.Create(Module + ".step_zero"),
                H("Zero is absorbing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every digit fixes displacement zero under the reverse update."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("step-neg-swap"),
                DeclarationHandle.Create(Module + ".step_neg_swap"),
                H("Sign reversal swaps the labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If e is selected from s and d, then d is selected from -s and e, and the new displacement is the negative of the original update."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("step-stays-in-range"),
                DeclarationHandle.Create(Module + ".step_stays_in_range"),
                H("Invariant core interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For integer s between -floor(M/2) and floor(M/2), every reverse step stays in this interval. Divisibility and the extreme digit values give the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("run"),
                DeclarationHandle.Create(Module + ".run"),
                H("Run a finite reverse word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The run reads the input word in transition order, returning the terminal displacement and the word of matched output codes. At length zero its displacement is the initial one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("run-zero-state"),
                DeclarationHandle.Create(Module + ".run_zero_state"),
                H("Absorption persists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Starting at zero, every finite reverse word ends at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("run-word-value-accounting"),
                DeclarationHandle.Create(Module + ".run_wordValue_accounting"),
                H("Telescoped displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If a length-T run from s with input w returns (t,v), then s = 3^T t + wordValue(k,v) - wordValue(k,w)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("surviving-inputs-card-ge"),
                DeclarationHandle.Create(Module + ".survivingInputs_card_ge"),
                H("Two thirds of admissible words survive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k, positive length T with 3^T ≤ M, and nonzero integer s, at least 2·3^(T-1) input words of length T end at a nonzero displacement.")),
                    Paragraph(Text("An absorbing word has s = MA+B where A and B are balanced ternary sums of the output-minus-input large and small digit indicators. The B interval has width 3^T-1, strictly below M. Thus s fixes both evaluations, and balanced ternary uniqueness fixes both vectors. At some coordinate their joint difference is nonzero because s is nonzero. The six nonzero ordered indicator differences are distinct. All absorbing words share one input code at that coordinate, so deleting it injects the absorbing words into words of length T-1. This bounds their count by 3^(T-1)."))),
                DescribeRole.Theorem))));
}
