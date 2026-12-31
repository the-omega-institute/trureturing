using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class EvenFullWeightPauliObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "EvenFullWeightPauliObstruction", H("Even full-weight Pauli algebra obstruction"), Blocks(
            Paragraph(Text("The actual complex matrices of tensor Pauli strings on arbitrarily many qubits have a parity-sensitive transpose spin-flip action. The result supplies the algebraic obstruction in the even-output single-qubit branch of the arbitrary-unitary resource question asked by Roy and Gupta, arXiv:2609.28241v2, Section 6. The direct partial-trace bridge is verified on bit-string matrix entries, so the obstruction does not assume a Pauli basis expansion. The spectral and Choi reduction and the constructive finite-field sufficiency proof are separate written arguments. This module does not claim native verification of the full resource classification.")),
            Describe.Lean(DescribeId.Create("tensor-mul"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.tensor_mul"),
                H("Actual tensor matrix multiplication"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Represent tensor factors as matrix entries indexed by functions from the site set to the binary alphabet. Finite-product distributivity proves multiplication is factorwise."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spin-flip-mul"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.spinFlip_mul"),
                H("Spin-flip reverses multiplication"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual tensor Y matrix squares to the identity and ordinary transpose is complex-linear and reverses multiplication. Hence spin-flip is an anti-automorphism."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-pauli-fixed-even"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fullPauli_fixed_even"),
                H("Every even full-weight tensor Pauli is fixed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each single-qubit X, Y, or Z contributes one minus sign under transpose spin-flip. The total sign is positive when the site count is even."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-full-pauli-span"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_fullPauliSpan"),
                H("The entire complex full-weight span is fixed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Linearity over complex scalars, including the imaginary unit, extends the fixedness identity to every finite linear combination of actual full-weight Pauli matrices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-even-fullweight-logical-pauli"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_fullweight_logical_pauli"),
                H("No nonzero logical Pauli triple in the even full-weight span"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Applying complex-linear spin-flip to the ordered logical Pauli product reverses its sign by anticommutation but preserves the imaginary scalar and every full-weight operator. The third logical operator must vanish, contradicting its square being the identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-of-zero-partial-traces"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_zero_partial_traces"),
                H("Actual single-site zero partial traces force even spin parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Taking a physical single-site partial trace means summing the two entries obtained by updating the row and column bit strings to the same value at that site. If these sums vanish, flipping any site where the row and column labels agree negates the corresponding matrix element. The sparse tensor-Y spin-flip contributes the complementary signs, so their total is positive at even site count. This proves fixedness directly on arbitrary matrices, without assuming a basis expansion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-even-zero-partial-trace-logical-pauli"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_zero_partial_trace_logical_pauli"),
                H("No logical Pauli triple with actual zero single-site traces"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an even number of qubits, three actual arbitrary complex matrices with zero partial trace over each individual site cannot obey the logical Pauli ordered product and anticommutation relations with third square equal to identity. This is the direct algebraic obstruction required by the written Choi eigenspace reduction."))), DescribeRole.Theorem)
        )));
}
