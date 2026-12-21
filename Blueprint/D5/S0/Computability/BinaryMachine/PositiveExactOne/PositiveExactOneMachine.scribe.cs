using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.BinaryMachine.PositiveExactOne;

internal sealed class PositiveExactOneMachineDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From signed 3-SAT to positive exact-one clauses.",
        H("From signed 3-SAT to positive exact-one clauses"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-sat-poly-red-positive-exact-one"),
            DeclarationHandle.Create("D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneMachine.threeSAT_polyRed_positiveExactOne"),
            H("threeSAT_polyRed_positiveExactOne"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A binary transducer converts signed clauses of length at most three to triples of distinct positive labels. The exact-one gadgets preserve satisfiability, and malformed words map to an unsatisfiable instance."))),
            DescribeRole.Theorem))));
}
