using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.NandEvalMerge;

internal sealed class ThreeOperandAdderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/NandEvalMerge/ThreeOperandAdder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Truth-table evaluation and merging prove that the two generated netlists, the left-associated ripple form and the carry-save form produced by steps(64), agree on all 66 listed outputs under every input assignment.",
        H("Equivalence of two 64-bit three-operand adders"),
        Blocks(
            Paragraph(Text("The information-escape registration of outputs_equivalent is unfinished. Its "
                + "realization, variation, sensitivity and dependence proofs compile, but the source binding is "
                + "declared_unresolved with IE-C050 ClosedTruthReadout, incomplete_closure, rule "
                + "E8.compiled_expression_depth. The verdict and the missing evidence are recorded in "
                + "https://github.com/the-omega-institute/trureturing/issues/46070 under CLAUDE section 3.9. The "
                + "linked issue does not validate the registration; the theorem itself is checked by the Lean "
                + "kernel.")),
            Paragraph(Text("The inputs are 192 bits a_i, b_i, c_i for i from 0 to 63. Two NAND netlists are "
                + "built to compute A+B+C. The left netlist is (A+B)+C, two ripple-carry rows of full adders. The right netlist is "
                + "R+Q, where one row of full adders gives the bitwise sum R and the carry word Q, and a second row "
                + "adds R and Q shifted by one place. Full adders use nine NAND gates and half adders five.")),
            Paragraph(Text("In slice i a half adder turns the two carries of each netlist into a two-bit carry, and a "
                + "reference netlist builds a sum bit and a two-bit carry from R, Q and the previous reference carry. "
                + "Two evaluation-merge calls follow: the left one on the cut a_i, b_i, c_i and the two left carries, "
                + "the right one on the cut a_i, b_i, c_i, Q_(i-1) and the right carry, each merging its sum bit and "
                + "two-bit carry with the reference. At i = 0 the cut is a_0, b_0, c_0. A kernel-checked example, not a "
                + "registered theorem, counts 3,840 gate postings and 128 calls in steps(64), and outs(64) lists 66 output pairs: the 64 sum bits "
                + "and the two top bits. Reading the two netlists as adders rests on the generator construction "
                + "and is not a stated theorem.")),
            Describe.Lean(
                DescribeId.Create("three-operand-adder-outputs-equivalent"),
                DeclarationHandle.Create(Module + ".outputs_equivalent"),
                H("All 66 outputs agree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Running steps(64) under the single-write rule from the initial table with "
                        + "192 inputs returns a state s. The list outs(64) has 66 pairs, the two wires of each pair "
                        + "are in one class of s, and they have equal values under every input assignment.")),
                    Paragraph(Text("The Lean kernel evaluates the run and the class comparison of the 66 pairs. "
                        + "Soundness of the single-write rule, applied to the initial table, turns equal classes "
                        + "into equal values for all 2^192 input assignments."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S0/Computability/NandEvalMerge/Kernel"))]));
}
