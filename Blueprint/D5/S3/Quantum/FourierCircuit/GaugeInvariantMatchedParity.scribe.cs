using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class GaugeInvariantMatchedParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common signed matching of two Born null lines",
        H("Common signed matching of two Born null lines"), Blocks(
            Describe.Lean(DescribeId.Create("mub-orthogonal-signed-matching"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.actual_born_common_signed_matching"),
                H("Orthogonal matched Born null lines force the same signed matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two rank-three real Bloch Gram sectors from normalized complex spinors. Equal matched diagonal adjugate entries and strict paired bounds force both signed-minor axes to have nonzero entries at all four sites. Orthogonality then equates their products of within-pair signs. A common signed double transposition preserves both lines and each line has its own eigenvalue.")),
                    Paragraph(Text("As a consequence of the displayed matching and the adjugate identity, each invariant line for a signed double transposition has equal squared coordinates within each mate pair. The adjugate identity then gives the two cofactor equalities. The cofactor equalities remain explicit assumptions for the forward physical statement.")),
                    Paragraph(Text("If the two orthogonal lines have the same eigenvalue, they span its two-dimensional eigenspace. The matching is a self-adjoint involution with the two opposite eigenvalues of multiplicity two. Any axis orthogonal to both lines therefore belongs to the opposite eigenspace.")),
                    Paragraph(Text("Under a common site-sign change, existence of a common matching is preserved. Its relative sign is multiplied by the product of the four site signs."))), DescribeRole.Theorem))));
}
