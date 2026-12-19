using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class FixedPreparationReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A trace-weighted fixed preparation realizes the one-copy stochastic law.",
        H("Fixed preparation for one-copy stochastic readout"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-preparation-one-copy-realization"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_readout"),
                H("One preparation map realizes the law for every admitted table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a strictly positive effect E at most the identity and a positive semidefinite output state τ with trace one. The Choi matrix of the linear action X ↦ Tr(EX)τ is τ tensored with the transpose of E, which gives complete positivity. Fix this map before choosing the table. It gives successful normalized squared-entry readout on every density exactly when the table satisfies the fixed-state diagonal and paired-column conditions."))),
                DescribeRole.Theorem))));
}
