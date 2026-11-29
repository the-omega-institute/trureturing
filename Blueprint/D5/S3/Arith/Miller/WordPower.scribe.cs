using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Miller;

internal sealed class WordPowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A framed binary modular-power block",
        H("A framed binary modular-power block"), Blocks(
            Describe.Lean(DescribeId.Create("miller-word-power-code"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordPower.code"),
                H("The instruction block"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The thirteen-instruction block runs binary modular exponentiation. The loop " +
                    "starts at address seven and exits to address twenty. A caller may append " +
                    "any continuation and place any seven instructions before the block. The arithmetic is the word RAM with values and register " +
                    "addresses reduced modulo two to the word length, and natural-number " +
                    "program addresses. Subtraction is truncated at zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-power-ready"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordPower.Ready"),
                H("Entry registers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Ready(n,e,y,x,s) means that the program counter of s is seven, and " +
                    "registers zero, one, two, three, four and six contain one, n, e, y, x " +
                    "and two, respectively. The other registers and both tapes are arbitrary."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-power-frame"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordPower.Frame"),
                H("Preserved caller state"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Frame(s,f) says that f has the same input tape, output tape and memory " +
                    "as s outside registers two, three, four, five and seven. These five " +
                    "registers are the exponent, accumulator, current base and two temporaries."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-power-run-add"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordPower.run_add"),
                H("Composition of successful execution segments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Computability/lax2026wordram")), Blocks(Paragraph(Text(
                    "Running a plus b transitions is running a transitions and then, if that " +
                    "segment succeeds, running b more transitions from the resulting state. " +
                    "This identity also retains early termination as none. It adapts the " +
                    "run_add theorem in Lax13Proofs/Machine.lean."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("miller-word-power-block-runs"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordPower.block_runs"),
                H("Exact execution and preservation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "For every prefix of length seven, continuation, word length w, modulus n at least two, " +
                        "exponent e below two to the w, and y,x below n, assume w is at least " +
                        "twice the binary size of n and Ready(n,e,y,x,s). Then the machine " +
                        "executes exactly 9 size(e) + 4 countTrue(bits(e)) + 1 instructions " +
                        "to a state f whose program counter is twenty, whose exponent " +
                        "register is zero and whose accumulator is y times x to the e " +
                        "modulo n. Frame(s,f) holds. Binary size and the number of one bits " +
                        "are both zero at exponent zero.")),
                    Paragraph(Text(
                        "Each positive-exponent iteration costs nine instructions, with four " +
                        "additional instructions for a one bit. Both unreduced products are " +
                        "below n squared, which fits in the chosen word. The quotient times " +
                        "the modulus is at most the original product, so the three-instruction " +
                        "remainder operation is exact. The final zero-exponent jump costs one " +
                        "instruction. The final state is poised at the continuation address.")),
                    Paragraph(Text(
                        "This is an unconditional machine execution theorem for the modular-power " +
                        "block. It supplies neither the remaining Miller residue scan and base loop " +
                        "nor a primality characterization or the native runtime of a Lean function."))),
                DescribeRole.Theorem))));
}
