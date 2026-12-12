using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class IntegralSplitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/IntegralSplit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Split linear maps with free cokernel.", "integral-split", []),
        H("Splitting with a common range summand"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("range-splitting"),
                DeclarationHandle.Create(Module + ".exists_split"),
                H("Range, kernel and cokernel coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Over a principal ideal domain, assume that the target is finite free and " +
                    "the cokernel is free. The range is free by the submodule basis theorem. " +
                    "Projective lifting splits the surjections onto the range and cokernel. " +
                    "In the resulting coordinates the first source coordinate is the range " +
                    "restriction, the second target coordinate is the quotient map, and the " +
                    "original map sends a pair (r, k) to (r, 0)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-matrix"),
                DeclarationHandle.Create(Module + ".exists_block_matrix"),
                H("Inverse changes of basis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given finite bases for the source and target, transport product bases " +
                    "using the split equivalences and use the same range basis on both sides. " +
                    "The left change of basis takes original target coordinates to split " +
                    "coordinates. The right change takes split source coordinates to original " +
                    "coordinates. Both matrices have two-sided inverses, and their product " +
                    "with the original matrix between them is the range identity block with " +
                    "three zero blocks. The indices of the remaining blocks are the kernel " +
                    "and cokernel ranks."))),
                DescribeRole.Theorem))));
}
