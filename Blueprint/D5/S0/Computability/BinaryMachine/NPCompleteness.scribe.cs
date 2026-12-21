using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.BinaryMachine;

internal sealed class NPCompletenessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hardness of explicitly encoded 3-SAT.",
        H("Hardness of explicitly encoded 3-SAT"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-sat-np-hard"),
            DeclarationHandle.Create("D5/S0/Computability/BinaryMachine/NPCompleteness.threeSAT_np_hard"),
            H("threeSAT_np_hard"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Computability/rbarish2026binarymachine")),
            Blocks(Paragraph(Text("Every language in NP in the binary tape model reduces to encoded signed CNF with at most three literals per clause. The reduction emits a computation tableau and then converts its clauses to 3-CNF."))),
            DescribeRole.Theorem))));
}
