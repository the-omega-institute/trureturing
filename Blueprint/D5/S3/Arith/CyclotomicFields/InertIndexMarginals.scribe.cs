using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertIndexMarginalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorted marginals compute the auxiliary inert common index",
        H("Sorted marginals compute the auxiliary inert common index"), Blocks(
            Describe.Lean(DescribeId.Create("wss-marginal-prefix-optimum"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum"),
                H("One cutoff certifies the minimum over every compatible allocation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Within each child, the selected items form a prefix. The common cutoff supports every individual prefix cost with an affine term. Those terms cancel exactly over any competing allocation with the same total number of conjugate pairs. Finite capacities use only marginal indices within the selected and competing prefixes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-marginal-fixed-domination"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.fixed_and_marked_dominate"),
                H("Fixed and marked streams are strictly more expensive than mirrored free streams"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a finite truncation, keep one representative in each free sibling pair and mirror the other. Its ordinary radix-balanced collision increments in zero-based indexing are twice the index plus the earlier increment indexed by the quotient by q squared. For a fixed subtree with or without the rational point, the current-node increments are four times the index plus three or one, respectively. A comparison of child cutoffs gives the remaining weak inequalities. The marked fixed subtree has one marked child, q minus one unmarked fixed children and the same paired free children."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-marginal-recursive-bound"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.fixed_lookback"),
                H("A selected fixed prefix forces copies of the cheaper free prefix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A selected prefix of length j in any fixed child forces the first j entries of each free sibling stream ahead of it. Together they occupy distinct positions in the merged prefix. Thus the next fixed prefix has length at most the current length divided by one plus the number of free siblings. This proves the strict look-back used in the written induction for finite truncation and supplies a deterministic nested local construction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-marginal-root-cancellation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.marked_root_cancellation"),
                H("Removing the marked root collision term leaves the exact index cost"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the marked root only positive residue depths count. The executable merges the three streams and subtracts the exact root increment. It evaluates to sixteen for q equal to two and degree thirteen and to 47018132 at degree 16807. The cost-only algorithm takes linear many integer operations for fixed q. Its connection to a hypothetical genuine reflection field, the full inductive correctness of the executable and global lifting are written rather than Lean endpoints."))), DescribeRole.Theorem))));
}
