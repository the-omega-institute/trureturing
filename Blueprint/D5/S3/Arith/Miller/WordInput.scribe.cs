using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Miller;

internal sealed class WordInputDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Single-input preprocessing and capped Miller testing",
        H("Single-input preprocessing and capped Miller testing"), Blocks(
            Describe.Lean(DescribeId.Create("miller-word-input-program"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordInput.program"),
                H("The seventy-eight-instruction program"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "The program reads a single word n. Its twenty-one-instruction prefix " +
                        "stores n-1 in register twelve and repeatedly divides its even part " +
                        "by two, incrementing register thirteen. The first odd parity flag " +
                        "is retained as the constant one. A second halving loop counts the " +
                        "bits of the saved odd part and forms b = size(n-1)+1 in register " +
                        "fourteen. The prefix sets the base-loop constants, copies the odd " +
                        "part and valuation into the working registers, and jumps to " +
                        "address sixty-five.")),
                    Paragraph(Text(
                        "The fifty-five-instruction capped base loop follows at offset " +
                        "twenty-one. Its jump labels are shifted by twenty-one and its " +
                        "former halt redirects to address seventy-six. A write of register " +
                        "ten and a halt complete the program. Register addresses and values " +
                        "are reduced modulo 2^w; program addresses remain natural numbers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-single-input-runs"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordInput.single_input_runs"),
                H("Execution with canonical odd-part preprocessing"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "For all natural numbers w,n with n at least three and " +
                        "2(size(n-1)+1) at most w, put e = divMaxPow(n-1,2), " +
                        "k = padicValNat(2,n-1), b = size(n-1)+1, " +
                        "K = min(n,16(b+2)^2), B = K-1, N = K-2, and " +
                        "Q = 9 size(e) + 4 countTrue(bits(e)) + max(5,11k). " +
                        "Starting with zero memory, program counter zero, input [n] and " +
                        "empty output, there are a step count U and state f reached after " +
                        "U successful instructions. The next step halts, the input tape " +
                        "is empty, the output is [f.mem(10)], registers twelve and thirteen " +
                        "contain e and k, and U is at most N(Q+10)+4b+19.")),
                    Paragraph(Text(
                        "The final state satisfies WordLoop.Outcome(n,e,k,2,B,f). On " +
                        "acceptance, register ten is one, register eleven is B+1, and " +
                        "every base a from two through B satisfies a^e mod n = 1 or " +
                        "(a^e mod n)^(2^j) mod n = n-1 for some j below k. On rejection, " +
                        "register ten is zero and register eleven contains the least " +
                        "failing base in that interval. The output is therefore one binary flag.")),
                    Paragraph(Text(
                        "The canonical decomposition is 2^k e = n-1 with positive odd e. " +
                        "It gives size(n-1) = k+size(e). Stripping the k factors of two " +
                        "takes four instructions per factor and two for the final odd test. " +
                        "The size loop starts after its first guaranteed division and takes " +
                        "four instructions per remaining positive quotient, followed by its " +
                        "zero test. Together with initialization and the final setup, the " +
                        "prefix takes exactly 4b+8 steps. The width assumption keeps both " +
                        "halving counters, all input data and the register addresses exact. " +
                        "Transporting the capped-loop execution through relocation and " +
                        "adding the exit jump and write give the stated total bound.")),
                    Paragraph(Text(
                        "This theorem supplies a single-input word-RAM implementation of " +
                        "the bounded residue tests, without a GRH assumption. It does not " +
                        "identify acceptance with primality, prove an analytic small-base " +
                        "bound, or give a Turing-machine bit-operation bound. Inputs below " +
                        "three are outside its hypotheses."))),
                DescribeRole.Theorem))));
}
