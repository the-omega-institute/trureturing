using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.AsymptoticBoundary;
internal sealed class CFMPGoodSpokeFiniteDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPGoodSpokeFinite", H("Actual finite good-spoke incidence and threshold certificate"), Blocks(
            Describe.Lean(DescribeId.Create("good-double"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble"),
                H("Actual face-incidence count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count actual face slots for which both other edge slots have owners in the continuation set."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("good-double-mono"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble_mono"),
                H("Good-spoke monotonicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing the continuation set cannot decrease the doubled good-ring count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prune-subset"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_subset"),
                H("Continuation deletion shrinks the set"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One threshold deletion never adds an owner."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prune-preserves-feasible"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_preserves_feasible"),
                H("Feasible-set preservation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A subset satisfying the member thresholds survives deletion from any containing set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prune-eq-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_eq_iff"),
                H("Fixed-point threshold equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Deletion is a fixed point exactly when all its remaining members satisfy their count threshold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prune-iter-preserves-feasible"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_preserves_feasible"),
                H("Preservation through finite iteration"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A feasible subset survives any finite number of threshold deletions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prune-iter-count-mono"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_count_mono"),
                H("Upper count envelope after deletion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A candidate feasible subset cannot have a larger good-incidence count than the current iterated set."))), DescribeRole.Theorem))));
}
