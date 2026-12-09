using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class DoubleTranspositionBellReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal parity reduction under a simultaneous double transposition",
        H("Literal parity reduction under a simultaneous double transposition"), Blocks(
            Describe.Lean(DescribeId.Create("mub-parity-literal"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry"),
                H("The raw symmetry fixes each 4-by-4 site Gram to a four-entry form"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual permutation of the four site labels. Individual sector matrices need not commute with one another."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-parity-kernel"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign"),
                H("A unique kernel uses one of the two actual parity signs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual swap sends a kernel into the same kernel. Applying it twice then forces the eigenvalue sign."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-parity-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters"),
                H("Two orthogonal kernels yield complementary rank-one blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When two actual orthogonal kernels lie in the same parity plane, their live blocks are the trace times their complementary lines, and the third even block is fixed by the physical sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-parity-aggregated"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction"),
                H("Two physical caps share an orientation-free trace term"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rank-one odd block eliminates its shear from the summed overlap and leaves its trace times three minus that trace. The complete box exclusion and transfer to the physical rank-two Bell interface are written and independently replayed, not a native Lean endpoint of this module."))), DescribeRole.Theorem))));
}
