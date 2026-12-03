using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class CompoundExteriorPowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The characteristic polynomial of a matrix of ordered minors equals that of its exterior power.",
        H("Ordered minors and exterior powers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("compound-exterior-power-characteristic-polynomial"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/CompoundExteriorPower.compound_charpoly_eq_exteriorPower"),
                H("Characteristic polynomial in exterior-power coordinates"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("charpoly", Call("Compound", F.Id("A"), F.Id("k"))), Eq,
                    Call("charpoly", Call("ExteriorPower", F.Id("A"), F.Id("k")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real square matrix A on Fin n and any natural k, each ordered "
                    + "k-tuple corresponds to its underlying k-element subset. The dual "
                    + "coordinate of the exterior power on the images of the selected basis "
                    + "vectors evaluates to the determinant of the corresponding submatrix. "
                    + "Transposition in the dual-coordinate formula preserves the determinant. "
                    + "Reindexing leaves the characteristic polynomial unchanged."))),
                DescribeRole.Theorem))));
}
