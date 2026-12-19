using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class FixedPreparationReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A trace-weighted fixed preparation realizes the one-copy stochastic law.",
        H("Fixed preparation for one-copy stochastic readout"), Blocks(
            Describe.Lean(DescribeId.Create("positive-trace-weighted-preparation"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_exists"),
                H("A positive semidefinite pair defines a completely positive preparation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive semidefinite matrices E and τ, the linear action on every complex matrix X is X ↦ Tr(EX)τ. For every finite spectator and positive amplified input, the blockwise traces against E form a positive semidefinite spectator matrix. With B the spectator matrix given by B(r,s)=Tr(E X(r,s)), the flattened amplified image is τ⊗B, proving complete positivity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-preparation-one-copy-realization"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_readout"),
                H("One preparation map realizes the law for every admitted table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a strictly positive effect E at most the identity and a positive semidefinite output state τ with trace one. Choose one completely positive map acting as X ↦ Tr(EX)τ on all complex matrices. For every real table K, success on all positive semidefinite trace-one inputs means a success trace in (0,1] and the specified normalized squared-entry readout. Success is equivalent to each diagonal column equaling the squared-entry probability vector of τ and each reversed pair of off-diagonal columns summing to twice that vector."))),
                DescribeRole.Theorem))));
}
