using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class RecurrenceTheoryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimal order of polynomial-exponential modes.",
        H("Minimal order of polynomial-exponential modes"),
        Blocks(Describe.Lean(
            DescribeId.Create("least-eventual-recurrence-order"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/RecurrenceTheory.least_eventual_recurrence_order"),
            H("Minimal order of polynomial-exponential modes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("For distinct nonzero bases and nonzero envelopes, the characteristic polynomial is the product of the linear factors raised to one plus the envelope degrees. The forward shift lowers the degree of an envelope after subtraction of its own base, and powers of the other shifted factors isolate each mode. Field change transfers the two recurrence bounds by scalar retraction and specialization away from poles."))),
            DescribeRole.Theorem))));
}
