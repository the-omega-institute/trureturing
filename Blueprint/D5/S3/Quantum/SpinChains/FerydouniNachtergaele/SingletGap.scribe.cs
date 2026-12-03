using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class SingletGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first positive singlet-chain eigenvalue",
        H("The first positive singlet-chain eigenvalue"),
        Blocks(Describe.Lean(
            DescribeId.Create("singletgap-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletGap.gap_is_least_positive"),
            H("The first positive singlet-chain eigenvalue"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The local projection coercivity estimate uses the positive sine weights on the open bond interval. The sine insertion attains the bound at the first positive eigenvalue."))),
            DescribeRole.Theorem))));
}
