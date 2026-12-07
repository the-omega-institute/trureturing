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
                Blocks(Paragraph(Text("For equal tags, the actual off-diagonal entry is the signed output coordinate divided by eight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-numerator-equivalence"),
                DeclarationHandle.Create(Module + "numerator_height_equivalence"),
                H("Height-preserving bijection for ramified and inert factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the removed factor is coprime to the retention denominator and supported on two and primes congruent to three modulo four, multiplication of the signed horizontal coordinate by that factor is a bijection between the specified least even payload two sets at every exact matrix-entry height. Division is its inverse, the vertical axis is fixed, and the signed coherence integer scales by the same factor. The open and closed cases are both included."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-closed-poles"),
                DeclarationHandle.Create(Module + "closed_poles"),
                H("The two closed-ellipse poles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At either pole the least even payload is two and the least matrix-entry denominator is four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-height-split-five"),
                DeclarationHandle.Create(Module + "split_five_lowers_height"),
                H("A strict example for the split factor five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At retentions one sixth and five sixths, the respective open-ellipse points have signed coordinates one tenth and one half. Their exact matrix-entry heights are eighty and sixteen."))),
                DescribeRole.Theorem))));
}
