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
                Blocks(Paragraph(Text("The start state must be live and map to class zero. "
                    + "For each live state and each of the four scanned symbols, a move must "
                    + "have a live successor. After mapping successors to classes, the "
                    + "instruction must match the instruction from the chosen row source for "
                    + "the state's class. A row source may lie outside the live domain, and "
                    + "a class index may have no live preimage."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("run-eq"),
                DeclarationHandle.Create($"{Module}.run_eq"),
                H("Exact execution from every live state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a quotient table, start the original machine in a "
                    + "live state and the quotient in its class, with the same tape. At every "
                    + "fuel the runs exhaust fuel together or halt with the same decision and "
                    + "full tape. Each move preserves the written symbol and head movement and "
                    + "leaves the original successor live."))),
                DescribeRole.Theorem))));
}
