using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class ReciprocalLaurentGreenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite Hermitian Laurent edge form is nondegenerate and isolates amplitudes at reciprocal-conjugate roots with a perturbation bound.",
        H("Reciprocal Laurent boundary form"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("modal-extraction"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/ReciprocalLaurentGreen.modal_extraction"),
                H("Modal extraction by the sharp Laurent Green form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A nonzero maximal Laurent coefficient ensures the finite edge form is nondegenerate.")),
                    Paragraph(Text("For a complete family of distinct reciprocal-conjugate characteristic roots the paired moments are nonzero. Each local block has a unique modal expansion, with amplitudes read by the sharp Green pairing.")),
                    Paragraph(Text("The explicit perturbation estimate controls the response of each extracted amplitude to errors in the finite block."))),
                DescribeRole.Theorem)
        ), []));
}
