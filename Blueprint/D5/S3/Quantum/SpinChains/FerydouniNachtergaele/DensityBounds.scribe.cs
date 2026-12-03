using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class DensityBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint-block bound on the excited compression",
        H("Disjoint-block bound on the excited compression"),
        Blocks(Describe.Lean(
            DescribeId.Create("densitybounds-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds.excitedTripletMax_block_upper"),
            H("Disjoint-block bound on the excited compression"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Fixed blocks give an upper estimate for the maximal excited triplet expectation. Each block costs its ground maximum plus a tolerance and a penalty proportional to its singlet expectation. Summing the singlet penalties costs a bounded amount at fixed block size because the trial state has singlet energy equal to the finite-chain gap."))),
            DescribeRole.Theorem))));
}
