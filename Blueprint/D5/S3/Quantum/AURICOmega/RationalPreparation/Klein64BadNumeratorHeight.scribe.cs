using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64BadNumeratorHeightDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact matrix-entry height under removal of Klein64 retention numerator factors.",
        H("Exact matrix-entry height under removal of numerator factors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-height-cross-entry"),
                DeclarationHandle.Create(Module + "cross_entry"),
                H("The signed cross-sheet matrix entry"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For tag zero on each of the two sheets, the actual cross-sheet matrix entry is the signed horizontal output coordinate divided by eight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-numerator-equivalence"),
                DeclarationHandle.Create(Module + "numerator_height_equivalence"),
                H("Height-preserving bijection for ramified and inert factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let a, b and q be positive integers, with b coprime to q and supported on two and primes congruent to three modulo four. At each exact matrix-entry height, multiplication of the signed horizontal coordinate by b gives a bijection from the least-even-payload-two set at retention a/q to that at retention ba/q. Division by b is its inverse, the vertical axis is fixed, and the signed coherence integer scales by b. Both the open and closed ellipse are included."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-split-five"),
                DeclarationHandle.Create(Module + "split_five_lowers_height"),
                H("A strict example for the split factor five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At retentions one sixth and five sixths, the respective open-ellipse points have signed coordinates one tenth and one half. Both vertical coordinates are zero. Their exact matrix-entry heights are eighty and sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-split-five-refutation"),
                DeclarationHandle.Create(Module + "split_five_refutation"),
                H("Five does not preserve all matrix-entry heights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The concrete pair refutes preservation of the same exact matrix-entry height when a positive retention is multiplied by five and the resulting retention is at most one."))),
                DescribeRole.Theorem),
            Paragraph(Text("At each pole on the closed vertical axis, the frozen MatrixEntryHeight.exact_height gives height four at payload two. The coherence deficit is zero there, so the two poles are excluded from the open ellipse.")),
            Paragraph(Text("The source is Removing inert and ramified numerator factors at every matrix height, in numerator-bad-factor-reduction.md at revision 4ea293cb64e95e1488cffada95ab3b104c3ef127. See formalization request 1621.")))));
}
