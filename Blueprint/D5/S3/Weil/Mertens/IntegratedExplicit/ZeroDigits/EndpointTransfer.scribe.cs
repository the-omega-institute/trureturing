using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class EndpointTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/EndpointTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Averaged shift of a half-open window", "algebraically-proved"),
        H("Averaged shift of a half-open window"),
        Blocks(
            Describe.Lean(DescribeId.Create("averaged-shift-mass-le"),
                DeclarationHandle.Create(Module + ".averaged_shift_mass_le"),
                H("Averaged shift mass le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The shifted indicator can differ only in closed neighborhoods of the two endpoints. Average the resulting log bound against a nonnegative kernel with finite weighted second moment."))),
                DescribeRole.Theorem))));
}
