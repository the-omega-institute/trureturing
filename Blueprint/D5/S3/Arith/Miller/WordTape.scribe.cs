using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Miller;

internal sealed class WordTapeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tape input and output for capped Miller testing",
        H("Tape input and output for capped Miller testing"), Blocks(
            Describe.Lean(DescribeId.Create("miller-word-tape-program"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordTape.program"),
                H("The seventy-instruction program"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The program reads n, e, k and b from the input tape. Its thirteen-instruction " +
                    "initializer sets the constants, copies e and k into the working registers, " +
                    "and jumps to address fifty-seven, the relocated cap entry. The fifty-five " +
                    "instructions of the capped base loop follow at offset thirteen. Every jump " +
                    "label is increased by thirteen, and its former halt becomes a jump to " +
                    "address sixty-eight. The final two instructions write register ten and halt. " +
                    "Program addresses are natural numbers; register addresses and values are " +
                    "reduced modulo two to the word length."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-tape-runs"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordTape.tape_runs"),
                H("Execution from the standard initial state"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "For all natural numbers w,n,e,k,b, assume n is at least three, " +
                        "n is below 2^b, w is at least 2b, and both e and k are below 2^w. " +
                        "Put K = min(n,16(b+2)^2), B = K-1, N = K-2, and " +
                        "Q = 9 size(e) + 4 countTrue(bits(e)) + max(5,11k). Starting with " +
                        "zero memory, program counter zero, input [n,e,k,b] and empty output, " +
                        "there are a natural number U and a state f reached after U successful " +
                        "instructions. Its next step halts, its input tape is empty, its output " +
                        "is [f.mem(10)], and U is at most N(Q+10)+24.")),
                    Paragraph(Text(
                        "The state satisfies WordLoop.Outcome(n,e,k,2,B,f). On acceptance, " +
                        "register ten is one, register eleven is B+1, and every base a from two " +
                        "through B satisfies a^e mod n = 1 or, for some j below k, " +
                        "(a^e mod n)^(2^j) mod n = n-1. On rejection, register ten is zero " +
                        "and register eleven holds the least failing base in that interval. " +
                        "Thus the output contains exactly one binary decision.")),
                    Paragraph(Text(
                        "A successful original execution prefix transports through the relocated " +
                        "instruction list while preserving memory and tapes. The proof only " +
                        "transports successful prefixes: executing a halt is not preserved when " +
                        "that instruction is redirected. Arrival at the old halt is preserved. " +
                        "At address fifty-six, a jump to sixty-eight and the output instruction " +
                        "take two more steps, reaching the final halt at sixty-nine. Adding " +
                        "the thirteen initializer steps to the capped-loop envelope gives " +
                        "the constant twenty-four.")),
                    Paragraph(Text(
                        "The width hypotheses imply b is at least two and w at least four, " +
                        "so all register addresses through fourteen fit, as do the four inputs. " +
                        "This theorem executes the bounded residue tests for supplied e,k,b. " +
                        "It supplies neither preprocessing from n alone, a primality " +
                        "characterization, nor a bit-operation complexity bound."))),
                DescribeRole.Theorem))));
}
