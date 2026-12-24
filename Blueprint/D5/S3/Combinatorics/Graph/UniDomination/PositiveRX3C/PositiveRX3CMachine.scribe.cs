using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C;

internal sealed class PositiveRX3CMachineDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From positive exact-one clauses to regular exact cover.",
        H("From positive exact-one clauses to regular exact cover"),
        Blocks(Describe.Lean(
            DescribeId.Create("positive-to-rx3c-poly-red"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CMachine.positiveToRX3C_polyRed"),
            H("positiveToRX3C_polyRed"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Computability/dockeretal2026exactcover")),
            Blocks(Paragraph(Text("Occurrence gadgets yield distinct triples and exactly three incidences for each element. The polynomial-time transducer emits the incidence matrix that the regular exact-cover decoder reads."))),
            DescribeRole.Theorem))));
}
