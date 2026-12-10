using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class AlgebraicCommutantsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational algebra commuting with a single meridian",
        H("The single-meridian algebra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cone-address-single-algebra"),
                DeclarationHandle.Create(Module + "cone_commutant_alg_equiv"),
                H("The single-meridian commutant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational operators commuting with one meridian are isomorphic as a rational algebra to a product of two four-by-four rational matrix algebras. Addition and multiplication in the product are componentwise. The meridian flips the first corner bit in both copies. A commuting matrix has equal diagonal blocks and equal off-diagonal blocks. Their sum and difference are its matrices on the two sign spaces. Taking half the sum and half the difference recovers the original blocks."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the full simultaneous corner action, the eight published entry coordinates identify the rational orbit-sum basis. Each copy matrix unit is tensored with the identity I for equal corners or the matrix K for distinct corners. The averaging projector A in the published full-holonomy algebra has every entry equal to one quarter. Thus K = 4A − I, and A squared equal to A gives K squared equal to 3I plus 2K.")))));
}
