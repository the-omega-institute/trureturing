using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class RealificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Realification preserves the table with twice the child dimension",
        H("Realification preserves the table with twice the child dimension"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-gram-doubling"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realify_density"),
            H("Realification preserves the table with twice the child dimension"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The real matrix of complex multiplication preserves positivity. The same factor multiplies the squared block norms and the purity."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("retained-gram-explicit-realification"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_reading"),
                H("The explicit trace-one realification preserves the table"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with a positive semidefinite trace-one matrix. Realify each complex entry as a two-by-two real block and divide the full matrix by two. The chosen index equivalence keeps the parent labels fixed. The resulting matrix is positive semidefinite, has trace one and has the same normalized reading."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("retained-gram-realification-budget"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_budget"),
                H("An integer block lift doubles the given denominator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each Gaussian integer supplies its real and imaginary coordinates for the four entries of the realification block. Division by two makes the new denominator twice the given Gaussian denominator."))),
                DescribeRole.Theorem))));
}
