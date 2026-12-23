using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class SingletInsertionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sine-weighted singlet insertion",
        H("Sine-weighted singlet insertion"),
        Blocks(Describe.Lean(
            DescribeId.Create("singletinsertion-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletInsertion.exact_insertion_eigen"),
            H("Sine-weighted singlet insertion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The cup inserts the unnormalized spin-one singlet with magnetic coefficients +1, −1, +1. A sine-weighted sum of insertions into a nonzero ground word state is nonzero and is an eigenvector of the longer open singlet chain."))),
            DescribeRole.Theorem))));
}
