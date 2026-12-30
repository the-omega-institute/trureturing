using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class ReferenceControllerStarBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two full six-state instruction words require two distinct shared composition nodes.",
        H("A composition lower bound for the fixed six-state table"),
        Blocks(
            Paragraph(Text(
                "List nodes in topological order. An input node reads the current state or the scanned "
                + "symbol. Other nodes are fixed literals, halfword exchanges, fixed permutations of "
                + "whole axes, or binary affine compositions. Each gate names only earlier nodes. "
                + "Multiple later gates and either exit may refer to the same earlier node. The "
                + "two exits supply full next-state and opcode words.")),
            Describe.Lean(
                DescribeId.Create("reference-controller-star-bound"),
                DeclarationHandle.Create($"{Module}.result"),
                H("A single shared composition cannot supply both full outputs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "There is no such circuit with at most one composition that reproduces all "
                        + "twenty-four reference rows, either with the original word encoding or "
                        + "with the natural same-axis recoding. The row condition always compares "
                        + "both complete output words.")),
                    Paragraph(Text(
                        "Use the original rows at state and symbol zero, at state zero and symbol "
                        + "three, and at state four and symbol zero. Their word pairs are (0,7), "
                        + "(1,8), and (2,5). The natural recoded pairs are (0,67), (1,128), and "
                        + "(2,65). Each output depends on both inputs.")),
                    Paragraph(Text(
                        "The topological induction shows that a node using at most one composition "
                        + "either depends on just one input or has the same zeros as the unique "
                        + "composition node. Every unary gate preserves and reflects whole-word "
                        + "zero. Both outputs must therefore have the same zeros if there is a "
                        + "single composition. On state zero and blank, next is zero while opcode "
                        + "is nonzero."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The allowed axis permutations extend the O1 same-axis term language. The bound "
                + "also holds when they are omitted. It counts distinct composition nodes "
                + "with sharing, and leaves total gates, depth, literals, and the optimal "
                + "cost open. An output projection can select a zero axis from a nonzero word, "
                + "so the whole-word argument cannot be transferred to arbitrary output projections.")))));
}
