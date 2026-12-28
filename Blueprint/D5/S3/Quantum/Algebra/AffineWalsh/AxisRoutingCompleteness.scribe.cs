using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisRoutingCompletenessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic routing gives full expressiveness. First-two exchange gives precisely the functions local to its two axis blocks.",
        H("Expressiveness of fixed axis routing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("representable-with-cycle"),
                DeclarationHandle.Create($"{Module}.representable_with_cycle"),
                H("Every finite-arity word function has a fixed representing term"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given any function on n word inputs, choose one term that works on every assignment. Its operations are composition, halfword exchange, and the same cyclic axis permutation on both halves. Every word is available as a fixed literal. At arity zero the term supplies the chosen constant.")),
                    Paragraph(Text("For each input the construction makes three temporary words using zero, one, and two rotations. At output axis k, the copy rotated by k minus i modulo three carries the original axis i. The three axis-local views can therefore each reconstruct the entire original assignment. On arbitrary temporary words the construction evaluates the function separately on the assignment reconstructed by each axis and keeps that output axis. On rotation assignments all three reconstructions agree.")),
                    Paragraph(Text("The axis-local construction gives a fixed XOR-free term on the temporary inputs. Substituting the original input or its indicated rotation for each variable preserves evaluation by induction over the term. The resulting term uses only the original input variables."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("representable-with-exchange-iff-block-local"),
                DeclarationHandle.Create($"{Module}.representable_iff_exchange_local"),
                H("First-two exchange gives two blocks of dependence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With first-two exchange as the sole router, one fixed term represents the function at every assignment exactly when each output axis depends only on the input pairs in its own block. The blocks are {0, 1} and {2}. In particular the first two output axes are independent of input axis two, and output axis two is independent of the first two input axes.")),
                    Paragraph(Text("Composition and halfword exchange act axiswise. First-two exchange stays within the two blocks, so terms preserve agreement on each block. For the converse, supply each input and its exchanged copy to the axis-local construction. From the two same-axis views, a requested output axis reconstructs the input pairs in its own block. Entries outside that block may be filled arbitrarily. The existing fixed-term substitution inserts the original inputs and their exchanges into the axis-local term.")),
                    Paragraph(Text("The argument includes arity zero. Its single empty assignment needs only a fixed word literal."))),
                DescribeRole.Theorem))));
}
