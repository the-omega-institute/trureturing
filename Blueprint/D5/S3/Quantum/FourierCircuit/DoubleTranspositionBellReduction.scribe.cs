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
                H("A nonzero vector proportional to its swap has swap factor 1 or −1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Swap invariance preserves the kernel of a matrix. When the kernel is one-dimensional, this gives the proportionality for every nonzero kernel vector. Applying the swap twice forces the square of the proportionality factor to be one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-parity-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters"),
                H("Two orthogonal kernels give complementary line-supported blocks of rank at most one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two real symmetric blocks act by their traces along complementary unit lines and vanish on their respective kernel lines. A nonzero trace gives rank one, and a zero trace gives the zero block. The third block is fixed when the three blocks sum to three times the identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-parity-aggregated"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction"),
                H("With block sum three times the identity, the two contractions with a determinant-zero block depend only on its trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three symmetric blocks sum to three times the identity. When the last block has determinant zero and trace ν, its contractions with the first two sum to ν(3−ν)."))), DescribeRole.Theorem))));
}
