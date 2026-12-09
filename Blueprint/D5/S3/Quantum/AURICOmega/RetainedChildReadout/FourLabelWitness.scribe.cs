using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class FourLabelWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational four-label table has a complex one-level realization",
        H("A rational four-label table has a complex one-level realization"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-gram-four-complex"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.complex_four_label_realization"),
            H("A rational four-label table has a complex one-level realization"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The four explicit two-dimensional complex vectors give the table whose numerator is an integer four-by-four matrix with total twenty-two."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("retained-gram-four-real"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.real_four_label_obstruction"),
            H("The same table has no real single-level realization"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The real positive quadratic form forces the remaining off-diagonal entry to be the sum of two sign products. Its square would have to equal two."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("retained-gram-four-not-inclusion"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.result"),
            H("Complex single-level tables are not all real single-level tables"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The explicit table refutes the claim that every complex single-level "
                + "four-label table admits a real single-level realization."))),
            DescribeRole.Theorem))));
}
