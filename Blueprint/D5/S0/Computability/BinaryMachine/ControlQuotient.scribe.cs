using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.BinaryMachine;

internal sealed class ControlQuotientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/BinaryMachine/ControlQuotient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked finite control quotients preserve the complete tape observation at every fuel.",
        H("Finite control quotients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("certify"),
                DeclarationHandle.Create($"{Module}.certify"),
                H("Check the control rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every live state, all four possible scanned symbols "
                    + "must preserve the live domain and agree with the representative after "
                    + "mapping successors to classes. The table also certifies the start class."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("run-eq"),
                DeclarationHandle.Create($"{Module}.run_eq"),
                H("Exact execution from every live state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite class count, any original machine, any live "
                    + "state and any input tape, both runs with the same fuel have identical "
                    + "observations. They have the same exhaustion behavior and return the "
                    + "same decision and full tape when they halt. Each step preserves the "
                    + "write and head movement and leaves the next original state live."))),
                DescribeRole.Theorem))));
}
