using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.NandEvalMerge;

internal sealed class KernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/NandEvalMerge/Kernel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A NAND wire table with union-find classes merges wires only after six-wire truth-table evaluation.",
        H("Truth-table evaluation and merging on NAND circuits"),
        Blocks(
            Paragraph(Text("A state is a table of wires with union-find classes. Wire 0 is the constant false, "
                + "wire 1 the constant true, wires 2 to n+1 are the primary inputs 0 to n-1, and every later "
                + "wire is a two-input NAND gate whose inputs are older wires. The value sem(s,env,w) of a wire "
                + "under an input assignment env is computed by recursion on the gate table.")),
            Paragraph(Text("There are two operations. positNand(a,b) appends the gate NAND(a,b) over existing wires. "
                + "evalMerge(pairs,cut,cone) takes at most six cut wires with pairwise different classes, none in "
                + "the class of a constant. The class of the k-th cut wire receives the 64-bit word whose bit m is "
                + "bit k of m, the classes of the constants receive the all-zero and all-ones words, and the cone "
                + "gates are evaluated in order on words by bitwise NAND. If every listed pair has two class words "
                + "that agree, all listed pairs are merged; otherwise the call is rejected.")),
            Paragraph(Text("The two rules differ when a cone gate lands in a class that already holds a different "
                + "word. The single-write rule rejects the call. The conflict-mask rule records the differing bits "
                + "in a mask d of cut assignments and requires the pair words to agree only outside d. A certificate "
                + "is a list of steps, and run executes it, returning none as soon as a step is rejected.")),
            Paragraph(Text("A state is well formed when gate inputs are older wires, wires 0 and 1 are the "
                + "constants, and every parent link joins two existing wires with equal values under every "
                + "input assignment.")),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-wf-init"),
                DeclarationHandle.Create(Module + ".wf_init"),
                H("The initial table is well formed"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every number n of inputs, the table with the two constants and n "
                    + "input wires, each in its own class, is well formed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-sem-spec"),
                DeclarationHandle.Create(Module + ".sem_spec"),
                H("The semantics is the circuit semantics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a well-formed state and for every input assignment env, wire 0 has "
                    + "value false and wire 1 value true, a wire defined as input i has value env(i), and a wire "
                    + "defined as NAND(a,b) has value not(sem(a) and sem(b)). The recursion is well founded "
                    + "because gate inputs are older wires."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-run-sound"),
                DeclarationHandle.Create(Module + ".run_sound"),
                H("Both rules are sound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under either rule, if a certificate run from a well-formed state s returns "
                        + "a state s', then s' is well formed, and any two wires u and v with find(s',u) = "
                        + "find(s',v) satisfy sem(s',env,u) = sem(s',env,v) for every input assignment env.")),
                    Paragraph(Text("Fix env and let m be the truth-table row spelled by the values of the cut "
                        + "classes under env; m is below 64 because the cut has at most six wires. By induction "
                        + "along the cone, bit m of every class word equals the value of that class under env, "
                        + "and bit m of the conflict mask is zero: a disagreement at a class is recorded only in "
                        + "bits where one of the two words is wrong, and both words are right at row m. A merged "
                        + "pair agrees outside the mask, hence at row m, hence under env. Every merge therefore "
                        + "joins wires with equal values, which preserves well-formedness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-step-mono"),
                DeclarationHandle.Create(Module + ".step_mono"),
                H("The conflict-mask rule accepts what the single-write rule accepts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every state s and step t, if the single-write rule executes t on s "
                    + "with result s', then the conflict-mask rule executes t on s with the same result s'. "
                    + "No well-formedness is assumed. An accepting single-write evaluation never meets a "
                    + "disagreement, so the mask stays zero and the pair tests coincide. The converse fails, as "
                    + "the example below shows."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-agree"),
                DeclarationHandle.Create(Module + ".evalMerge_agree"),
                H("The two rules coincide on independent cuts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let s be well formed and let the cut be semantically independent: for every "
                        + "assignment beta of truth values to the cut wires there is an input assignment env with "
                        + "sem(s,env,cut_j) = beta(j) for all j. Then evalMerge under the single-write rule and "
                        + "under the conflict-mask rule return the same result, including the case where both "
                        + "reject.")),
                    Paragraph(Text("Every one of the 64 rows is realised by some input assignment, and at every "
                        + "realised row every class word is correct. Two words that are correct at all rows are "
                        + "equal, so a class never meets a different word, the conflict branch is never taken and "
                        + "the two evaluations proceed identically.")),
                    Paragraph(Text("Independence cannot be dropped. With two inputs x and y, build P = NAND(x, "
                        + "NAND(x,x)), Q = NAND(y, NAND(y,y)) and NAND(P, NAND(Q,Q)), and merge P with 1 on the "
                        + "cut x and the last gate with 1 on the cut x, y. The call that merges Q with 1 on the "
                        + "cut Q is rejected by the single-write rule and accepted by the conflict-mask rule. "
                        + "Q is constantly true, so no row with Q = false is realised, and the cone writes into the class "
                        + "of the constant true a word that differs from the all-ones word exactly at those rows."))),
                DescribeRole.Theorem))));
}
